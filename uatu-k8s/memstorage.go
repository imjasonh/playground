package uatuk8s

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/binary"
	"fmt"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	apierrors "k8s.io/apimachinery/pkg/api/errors"
	"k8s.io/apimachinery/pkg/api/meta"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/conversion"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/apimachinery/pkg/watch"
	"k8s.io/apiserver/pkg/storage"
)

// randIntn draws a deterministic integer in [0, n) from crypto/rand (which
// calls WASI random_get seeded by uatu::Cluster).
func randIntn(n int) int {
	if n <= 1 {
		return 0
	}
	var b [8]byte
	_, _ = rand.Read(b[:])
	return int(binary.LittleEndian.Uint64(b[:]) % uint64(n))
}

type storedRecord struct {
	key  string
	rv   uint64
	data []byte
}

type historyEvent struct {
	rv     uint64
	key    string
	evType watch.EventType
	data   []byte
	prev   []byte
}

type memWatcher struct {
	id        int64
	prefix    string
	recursive bool
	pred      storage.SelectionPredicate
	newFunc   func() runtime.Object
	codec     runtime.Codec
	ch        chan watch.Event
	done      chan struct{}
	stopOnce  sync.Once
	onStop    func()
}

func (w *memWatcher) Stop() {
	w.stopOnce.Do(func() {
		if w.onStop != nil {
			w.onStop()
		}
		close(w.done)
		close(w.ch)
	})
}

func (w *memWatcher) ResultChan() <-chan watch.Event { return w.ch }

// memStorage is a deterministic in-memory implementation of
// k8s.io/apiserver/pkg/storage.Interface with fault injection at the storage
// layer (transient internal errors and watch drops).
type memStorage struct {
	mu        sync.Mutex
	rv        uint64
	compactRV uint64
	records   map[string]storedRecord
	history   []historyEvent
	watchers  map[int64]*memWatcher
	watchSeq  int64
	codec     runtime.Codec
	newFunc   func() runtime.Object
	ver       storage.APIObjectVersioner
	faultPct  *atomic.Int32
}

// StorageHub shares a single revision counter, fault knob, and watch-drop
// hook across all per-resource storage views so watch drops and faults work
// uniformly across the entire API server.
type StorageHub struct {
	mu       sync.Mutex
	rv       uint64
	uidSeq   atomic.Int64
	faultPct atomic.Int32
	stores   []*memStorage
}

// NewStorageHub creates a new StorageHub starting at revision 1.
func NewStorageHub() *StorageHub {
	return &StorageHub{rv: 1}
}

func (h *StorageHub) nextUID() types.UID {
	return types.UID(fmt.Sprintf("k8s-uid-%d", h.uidSeq.Add(1)))
}

// SetFaultPct sets the probability (0..100) that a storage operation returns a
// simulated transient internal error.
func (h *StorageHub) SetFaultPct(pct int32) {
	h.faultPct.Store(pct)
}

// FaultPct returns the current storage fault probability (0..100).
func (h *StorageHub) FaultPct() int32 {
	return h.faultPct.Load()
}

func (h *StorageHub) newStore(codec runtime.Codec, newFunc func() runtime.Object) *memStorage {
	h.mu.Lock()
	defer h.mu.Unlock()
	s := &memStorage{
		rv:       h.rv,
		records:  map[string]storedRecord{},
		watchers: map[int64]*memWatcher{},
		codec:    codec,
		newFunc:  newFunc,
		faultPct: &h.faultPct,
	}
	h.stores = append(h.stores, s)
	return s
}

// CompactAll advances the compaction revision to the current revision across
// all stores and closes active watchers, forcing subsequent stale watches to
// receive 410 Gone (ErrResourceVersionTooOld).
func (h *StorageHub) CompactAll() {
	h.mu.Lock()
	stores := append([]*memStorage(nil), h.stores...)
	h.mu.Unlock()

	for _, s := range stores {
		s.mu.Lock()
		s.compactRV = s.rv
		s.history = nil
		var toStop []*memWatcher
		for _, w := range s.watchers {
			toStop = append(toStop, w)
		}
		s.mu.Unlock()
		for _, w := range toStop {
			w.Stop()
		}
	}
}

// DropRandomWatch closes one deterministically chosen active watcher across
// all stores.
func (h *StorageHub) DropRandomWatch() {
	h.mu.Lock()
	stores := append([]*memStorage(nil), h.stores...)
	h.mu.Unlock()

	var all []*memWatcher
	for _, s := range stores {
		s.mu.Lock()
		ids := make([]int64, 0, len(s.watchers))
		for id := range s.watchers {
			ids = append(ids, id)
		}
		sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
		for _, id := range ids {
			all = append(all, s.watchers[id])
		}
		s.mu.Unlock()
	}
	if len(all) == 0 {
		return
	}
	all[randIntn(len(all))].Stop()
}

func (s *memStorage) maybeFault(op string) error {
	if s.faultPct == nil {
		return nil
	}
	pct := int(s.faultPct.Load())
	if pct <= 0 || randIntn(100) >= pct {
		return nil
	}
	return storage.NewInternalError(fmt.Errorf("simulated storage %s fault", op))
}

func (s *memStorage) Versioner() storage.Versioner { return s.ver }

func (s *memStorage) encode(obj runtime.Object) ([]byte, error) {
	return runtime.Encode(s.codec, obj)
}

func (s *memStorage) decode(data []byte, rv uint64, into runtime.Object) (runtime.Object, error) {
	obj, _, err := s.codec.Decode(data, nil, into)
	if err != nil {
		return nil, err
	}
	if err := s.ver.UpdateObject(obj, rv); err != nil {
		return nil, err
	}
	return obj, nil
}

func matchKey(key, prefix string, recursive bool) bool {
	if !recursive {
		return key == prefix
	}
	p := strings.TrimSuffix(prefix, "/")
	if p == "" {
		return true
	}
	return key == p || strings.HasPrefix(key, p+"/")
}

func (s *memStorage) notifyLocked(ev historyEvent) {
	s.history = append(s.history, ev)
	if len(s.history) > 2048 {
		s.history = s.history[len(s.history)-1024:]
	}
	ids := make([]int64, 0, len(s.watchers))
	for id := range s.watchers {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	for _, id := range ids {
		w := s.watchers[id]
		if !matchKey(ev.key, w.prefix, w.recursive) {
			continue
		}
		w.sendEvent(ev)
	}
}

func (w *memWatcher) sendEvent(ev historyEvent) {
	var curObj, prevObj runtime.Object
	if len(ev.data) > 0 {
		obj, _, err := w.codec.Decode(ev.data, nil, w.newFunc())
		if err != nil {
			return
		}
		_ = (storage.APIObjectVersioner{}).UpdateObject(obj, ev.rv)
		curObj = obj
	}
	if len(ev.prev) > 0 {
		if obj, _, err := w.codec.Decode(ev.prev, nil, w.newFunc()); err == nil {
			prevObj = obj
		}
	}

	curMatch := curObj != nil && (w.pred.Empty() || matches(w.pred, curObj))
	prevMatch := prevObj != nil && (w.pred.Empty() || matches(w.pred, prevObj))

	var out *watch.Event
	switch ev.evType {
	case watch.Added:
		if curMatch {
			out = &watch.Event{Type: watch.Added, Object: curObj}
		}
	case watch.Modified:
		switch {
		case curMatch && prevMatch:
			out = &watch.Event{Type: watch.Modified, Object: curObj}
		case curMatch && !prevMatch:
			out = &watch.Event{Type: watch.Added, Object: curObj}
		case !curMatch && prevMatch:
			out = &watch.Event{Type: watch.Deleted, Object: prevObj}
		}
	case watch.Deleted:
		if prevMatch {
			_ = (storage.APIObjectVersioner{}).UpdateObject(prevObj, ev.rv)
			out = &watch.Event{Type: watch.Deleted, Object: prevObj}
		}
	}
	if out == nil {
		return
	}
	select {
	case w.ch <- *out:
	default:
	}
}

func matches(p storage.SelectionPredicate, obj runtime.Object) bool {
	ok, err := p.Matches(obj)
	return err == nil && ok
}

func (s *memStorage) Create(ctx context.Context, key string, obj, out runtime.Object, _ uint64) error {
	if err := s.maybeFault("create"); err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	if _, exists := s.records[key]; exists {
		return storage.NewKeyExistsError(key, 0)
	}
	if err := s.ver.PrepareObjectForStorage(obj); err != nil {
		return err
	}
	data, err := s.encode(obj)
	if err != nil {
		return err
	}
	s.rv++
	rec := storedRecord{key: key, rv: s.rv, data: data}
	s.records[key] = rec
	s.notifyLocked(historyEvent{rv: s.rv, key: key, evType: watch.Added, data: data})
	if out != nil {
		if _, err := s.decode(data, rec.rv, out); err != nil {
			return err
		}
	}
	return nil
}

func (s *memStorage) Delete(
	ctx context.Context, key string, out runtime.Object, preconditions *storage.Preconditions,
	validateDeletion storage.ValidateObjectFunc, _ runtime.Object, _ storage.DeleteOptions,
) error {
	if err := s.maybeFault("delete"); err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	rec, exists := s.records[key]
	if !exists {
		return storage.NewKeyNotFoundError(key, int64(s.rv))
	}
	cur, err := s.decode(rec.data, rec.rv, s.newFunc())
	if err != nil {
		return err
	}
	if err := preconditions.Check(key, cur); err != nil {
		return err
	}
	if validateDeletion != nil {
		if err := validateDeletion(ctx, cur); err != nil {
			return err
		}
	}
	s.rv++
	delete(s.records, key)
	s.notifyLocked(historyEvent{rv: s.rv, key: key, evType: watch.Deleted, prev: rec.data})
	if out != nil {
		if _, err := s.decode(rec.data, s.rv, out); err != nil {
			return err
		}
	}
	return nil
}

func (s *memStorage) DeleteOnce(_ context.Context, key string, origState *storage.ObjState, out runtime.Object) error {
	if err := s.maybeFault("delete"); err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	rec, exists := s.records[key]
	if !exists {
		return storage.NewKeyNotFoundError(key, int64(s.rv))
	}
	if int64(rec.rv) != origState.Rev {
		return storage.NewResourceVersionConflictsError(key, int64(s.rv))
	}
	s.rv++
	delete(s.records, key)
	s.notifyLocked(historyEvent{rv: s.rv, key: key, evType: watch.Deleted, prev: rec.data})
	if out != nil {
		if _, err := s.decode(rec.data, s.rv, out); err != nil {
			return err
		}
	}
	return nil
}

func (s *memStorage) Get(ctx context.Context, key string, opts storage.GetOptions, objPtr runtime.Object) error {
	s.mu.Lock()
	defer s.mu.Unlock()

	rec, exists := s.records[key]
	if !exists {
		if opts.IgnoreNotFound {
			return runtime.SetZeroValue(objPtr)
		}
		return storage.NewKeyNotFoundError(key, int64(s.rv))
	}
	_, err := s.decode(rec.data, rec.rv, objPtr)
	return err
}

func (s *memStorage) GetList(ctx context.Context, key string, opts storage.ListOptions, listObj runtime.Object) error {
	s.mu.Lock()
	defer s.mu.Unlock()

	listPtr, err := meta.GetItemsPtr(listObj)
	if err != nil {
		return err
	}
	v, err := conversion.EnforcePtr(listPtr)
	if err != nil || v.Kind() != reflect.Slice {
		return fmt.Errorf("need ptr to slice: %v", err)
	}

	keys := make([]string, 0, len(s.records))
	for k := range s.records {
		if matchKey(k, key, opts.Recursive) {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)

	elemType := v.Type().Elem()
	for _, k := range keys {
		rec := s.records[k]
		obj, err := s.decode(rec.data, rec.rv, s.newFunc())
		if err != nil {
			return err
		}
		if !opts.Predicate.Empty() && !matches(opts.Predicate, obj) {
			continue
		}
		ov := reflect.ValueOf(obj)
		if elemType.Kind() == reflect.Ptr {
			v.Set(reflect.Append(v, ov))
		} else {
			v.Set(reflect.Append(v, ov.Elem()))
		}
	}
	return s.ver.UpdateList(listObj, s.rv, "", nil)
}

func (s *memStorage) GuaranteedUpdate(
	ctx context.Context, key string, destination runtime.Object, ignoreNotFound bool,
	preconditions *storage.Preconditions, tryUpdate storage.UpdateFunc, _ runtime.Object,
) error {
	if err := s.maybeFault("update"); err != nil {
		return err
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	rec, exists := s.records[key]
	var origObj runtime.Object
	var origRV uint64
	if !exists {
		if !ignoreNotFound {
			return storage.NewKeyNotFoundError(key, int64(s.rv))
		}
		origObj = s.newFunc()
	} else {
		var err error
		origObj, err = s.decode(rec.data, rec.rv, s.newFunc())
		if err != nil {
			return err
		}
		origRV = rec.rv
	}
	if err := preconditions.Check(key, origObj); err != nil {
		return err
	}

	updated, _, err := tryUpdate(origObj, storage.ResponseMeta{ResourceVersion: origRV})
	if err != nil {
		return err
	}
	if err := s.ver.PrepareObjectForStorage(updated); err != nil {
		return err
	}
	newData, err := s.encode(updated)
	if err != nil {
		return err
	}

	// No-op write: do not bump RV or emit a MODIFIED watch event.
	if exists && bytes.Equal(rec.data, newData) {
		if destination != nil {
			_, err := s.decode(rec.data, rec.rv, destination)
			return err
		}
		return nil
	}

	s.rv++
	s.records[key] = storedRecord{key: key, rv: s.rv, data: newData}
	evType := watch.Modified
	if !exists {
		evType = watch.Added
	}
	s.notifyLocked(historyEvent{rv: s.rv, key: key, evType: evType, data: newData, prev: rec.data})
	if destination != nil {
		if _, err := s.decode(newData, s.rv, destination); err != nil {
			return err
		}
	}
	return nil
}

func (s *memStorage) UpdateOnce(
	_ context.Context, key string, origState *storage.ObjState, obj runtime.Object, _ uint64,
	destination runtime.Object, ignoreNotFound bool,
) (*storage.ObjState, error) {
	if err := s.maybeFault("update"); err != nil {
		return nil, err
	}
	s.mu.Lock()
	defer s.mu.Unlock()

	rec, exists := s.records[key]
	if !exists && !ignoreNotFound {
		return nil, storage.NewKeyNotFoundError(key, int64(s.rv))
	}
	var curRev int64
	if exists {
		curRev = int64(rec.rv)
	}
	if curRev != origState.Rev {
		return nil, storage.NewResourceVersionConflictsError(key, int64(s.rv))
	}
	if err := s.ver.PrepareObjectForStorage(obj); err != nil {
		return nil, err
	}
	newData, err := s.encode(obj)
	if err != nil {
		return nil, err
	}

	if exists && bytes.Equal(rec.data, newData) {
		if destination != nil {
			if _, err := s.decode(rec.data, rec.rv, destination); err != nil {
				return nil, err
			}
		}
		return &storage.ObjState{Obj: obj, Rev: int64(rec.rv), Data: rec.data, Current: true}, nil
	}

	s.rv++
	s.records[key] = storedRecord{key: key, rv: s.rv, data: newData}
	evType := watch.Modified
	if !exists {
		evType = watch.Added
	}
	s.notifyLocked(historyEvent{rv: s.rv, key: key, evType: evType, data: newData, prev: rec.data})
	if destination != nil {
		if _, err := s.decode(newData, s.rv, destination); err != nil {
			return nil, err
		}
	}
	return &storage.ObjState{Obj: obj, Rev: int64(s.rv), Data: newData, Current: true}, nil
}

func (s *memStorage) Watch(ctx context.Context, key string, opts storage.ListOptions) (watch.Interface, error) {
	s.mu.Lock()
	defer s.mu.Unlock()

	var startRV uint64
	if opts.ResourceVersion != "" && opts.ResourceVersion != "0" {
		if parsed, err := strconv.ParseUint(opts.ResourceVersion, 10, 64); err == nil {
			startRV = parsed
		}
	}
	sendInit := (opts.SendInitialEvents != nil && *opts.SendInitialEvents) || opts.ResourceVersion == "0"
	if !sendInit && startRV > 0 && s.compactRV > 0 && startRV < s.compactRV {
		return nil, apierrors.NewResourceExpired(fmt.Sprintf("too old resource version: %d (%d)", startRV, s.compactRV))
	}

	s.watchSeq++
	id := s.watchSeq
	w := &memWatcher{
		id:        id,
		prefix:    key,
		recursive: opts.Recursive,
		pred:      opts.Predicate,
		newFunc:   s.newFunc,
		codec:     s.codec,
		ch:        make(chan watch.Event, 128),
		done:      make(chan struct{}),
	}
	w.onStop = func() {
		s.mu.Lock()
		delete(s.watchers, id)
		s.mu.Unlock()
	}

	// Send initial events if requested (WatchList / SendInitialEvents) or RV == "0".
	if sendInit {
		keys := make([]string, 0, len(s.records))
		for k := range s.records {
			if matchKey(k, key, opts.Recursive) {
				keys = append(keys, k)
			}
		}
		sort.Strings(keys)
		for _, k := range keys {
			rec := s.records[k]
			w.sendEvent(historyEvent{rv: rec.rv, key: k, evType: watch.Added, data: rec.data})
		}
		if opts.SendInitialEvents != nil && *opts.SendInitialEvents {
			bm := s.newFunc()
			if acc, err := meta.Accessor(bm); err == nil {
				acc.SetResourceVersion(strconv.FormatUint(s.rv, 10))
				acc.SetAnnotations(map[string]string{metav1.InitialEventsAnnotationKey: "true"})
			}
			select {
			case w.ch <- watch.Event{Type: watch.Bookmark, Object: bm}:
			default:
			}
		}
	} else if startRV > 0 && startRV < s.rv {
		for _, ev := range s.history {
			if ev.rv > startRV && matchKey(ev.key, key, opts.Recursive) {
				w.sendEvent(ev)
			}
		}
	}

	s.watchers[id] = w
	go func() {
		select {
		case <-ctx.Done():
			w.Stop()
		case <-w.done:
		}
	}()
	return w, nil
}

func (s *memStorage) Stats(_ context.Context) (storage.Stats, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return storage.Stats{ObjectCount: int64(len(s.records))}, nil
}

func (s *memStorage) ReadinessCheck() error { return nil }

func (s *memStorage) RequestWatchProgress(_ context.Context) error { return nil }

func (s *memStorage) GetCurrentResourceVersion(_ context.Context) (uint64, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.rv, nil
}

func (s *memStorage) EnableResourceSizeEstimation(_ storage.KeysFunc) error { return nil }

func (s *memStorage) CompactRevision() int64 {
	s.mu.Lock()
	defer s.mu.Unlock()
	return int64(s.compactRV)
}

var _ storage.Interface = (*memStorage)(nil)
