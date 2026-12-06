package main

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"path"
	"reflect"
	"sync/atomic"

	atev1 "go.ate.dev/substrate/api/infra/k8s/ate/v1"
	appsv1 "k8s.io/api/apps/v1"
	autoscalingv1 "k8s.io/api/autoscaling/v1"
	certificatesv1 "k8s.io/api/certificates/v1"
	coordinationv1 "k8s.io/api/coordination/v1"
	corev1 "k8s.io/api/core/v1"
	discoveryv1 "k8s.io/api/discovery/v1"
	eventsv1 "k8s.io/api/events/v1"
	networkingv1 "k8s.io/api/networking/v1"
	storagev1 "k8s.io/api/storage/v1"
	"k8s.io/apimachinery/pkg/api/meta"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/apimachinery/pkg/fields"
	"k8s.io/apimachinery/pkg/labels"
	"k8s.io/apimachinery/pkg/runtime"
	"k8s.io/apimachinery/pkg/runtime/schema"
	"k8s.io/apimachinery/pkg/runtime/serializer"
	"k8s.io/apimachinery/pkg/types"
	"k8s.io/apimachinery/pkg/util/validation/field"
	"k8s.io/apiserver/pkg/authentication/authenticator"
	"k8s.io/apiserver/pkg/authentication/user"
	"k8s.io/apiserver/pkg/authorization/authorizerfactory"
	"k8s.io/apiserver/pkg/endpoints/openapi"
	apirequest "k8s.io/apiserver/pkg/endpoints/request"
	genericregistry "k8s.io/apiserver/pkg/registry/generic/registry"
	"k8s.io/apiserver/pkg/registry/rest"
	genericapiserver "k8s.io/apiserver/pkg/server"
	"k8s.io/apiserver/pkg/storage"
	"k8s.io/apiserver/pkg/storage/names"
	"k8s.io/apiserver/pkg/util/compatibility"
	restclient "k8s.io/client-go/rest"
	"k8s.io/kube-openapi/pkg/common"
	openapiutil "k8s.io/kube-openapi/pkg/util"
	openapispec "k8s.io/kube-openapi/pkg/validation/spec"
)

var uidSeq atomic.Int64

func nextUID() types.UID {
	return types.UID(fmt.Sprintf("k8s-uid-%d", uidSeq.Add(1)))
}

type genericStrategy struct {
	runtime.ObjectTyper
	names.NameGenerator
	namespaced bool
	statusOnly bool
}

func (s genericStrategy) NamespaceScoped() bool { return s.namespaced }

func (s genericStrategy) PrepareForCreate(_ context.Context, obj runtime.Object) {
	if acc, err := meta.Accessor(obj); err == nil {
		if acc.GetUID() == "" {
			acc.SetUID(nextUID())
		}
		if acc.GetGeneration() == 0 {
			acc.SetGeneration(1)
		}
	}
}

func (s genericStrategy) PrepareForUpdate(_ context.Context, obj, old runtime.Object) {
	newAcc, err1 := meta.Accessor(obj)
	oldAcc, err2 := meta.Accessor(old)
	if err1 != nil || err2 != nil {
		return
	}
	if newAcc.GetUID() == "" {
		newAcc.SetUID(oldAcc.GetUID())
	}
	newRaw, _ := json.Marshal(obj)
	oldRaw, _ := json.Marshal(old)
	var newM, oldM map[string]any
	_ = json.Unmarshal(newRaw, &newM)
	_ = json.Unmarshal(oldRaw, &oldM)
	if s.statusOnly {
		// Preserve spec/metadata from old; keep only status from obj.
		if st, ok := newM["status"]; ok {
			oldM["status"] = st
		}
		merged, _ := json.Marshal(oldM)
		_ = json.Unmarshal(merged, obj)
		if acc, err := meta.Accessor(obj); err == nil {
			acc.SetResourceVersion(oldAcc.GetResourceVersion())
		}
		return
	}
	newSpec, _ := json.Marshal(newM["spec"])
	oldSpec, _ := json.Marshal(oldM["spec"])
	if string(newSpec) != string(oldSpec) {
		newAcc.SetGeneration(oldAcc.GetGeneration() + 1)
	} else {
		newAcc.SetGeneration(oldAcc.GetGeneration())
	}
}

func (s genericStrategy) Validate(_ context.Context, _ runtime.Object) field.ErrorList {
	return nil
}

func (s genericStrategy) ValidateUpdate(_ context.Context, _, _ runtime.Object) field.ErrorList {
	return nil
}

func (s genericStrategy) WarningsOnCreate(_ context.Context, _ runtime.Object) []string {
	return nil
}

func (s genericStrategy) WarningsOnUpdate(_ context.Context, _, _ runtime.Object) []string {
	return nil
}

func (s genericStrategy) AllowCreateOnUpdate(_ context.Context) bool      { return false }
func (s genericStrategy) AllowUnconditionalUpdate(_ context.Context) bool { return true }
func (s genericStrategy) Canonicalize(_ runtime.Object)                   {}

func objectAttrs(obj runtime.Object) (labels.Set, fields.Set, error) {
	acc, err := meta.Accessor(obj)
	if err != nil {
		return nil, nil, err
	}
	fs := fields.Set{
		"metadata.name":      acc.GetName(),
		"metadata.namespace": acc.GetNamespace(),
	}
	if pod, ok := obj.(*corev1.Pod); ok {
		fs["spec.nodeName"] = pod.Spec.NodeName
		fs["status.phase"] = string(pod.Status.Phase)
	}
	return labels.Set(acc.GetLabels()), fs, nil
}

func makeStore(
	scheme *runtime.Scheme,
	codec runtime.Codec,
	hub *memStorageHub,
	gvr schema.GroupVersionResource,
	singular string,
	namespaced bool,
	newFunc func() runtime.Object,
	newListFunc func() runtime.Object,
) (*genericregistry.Store, *statusREST) {
	prefix := "/" + path.Join(gvr.Group, gvr.Version, gvr.Resource)
	if gvr.Group == "" {
		prefix = "/" + path.Join("core", gvr.Version, gvr.Resource)
	}
	strat := genericStrategy{
		ObjectTyper:   scheme,
		NameGenerator: names.SimpleNameGenerator,
		namespaced:    namespaced,
	}
	mem := hub.newStore(codec, newFunc)
	st := &genericregistry.Store{
		NewFunc:                   newFunc,
		NewListFunc:               newListFunc,
		DefaultQualifiedResource:  gvr.GroupResource(),
		SingularQualifiedResource: schema.GroupResource{Group: gvr.Group, Resource: singular},
		KeyRootFunc: func(ctx context.Context) string {
			if !namespaced {
				return prefix
			}
			if ns, ok := apirequest.NamespaceFrom(ctx); ok && ns != "" {
				return path.Join(prefix, ns)
			}
			return prefix
		},
		KeyFunc: func(ctx context.Context, name string) (string, error) {
			if !namespaced {
				return path.Join(prefix, name), nil
			}
			ns, ok := apirequest.NamespaceFrom(ctx)
			if !ok || ns == "" {
				return "", fmt.Errorf("namespace required for %s", gvr.Resource)
			}
			return path.Join(prefix, ns, name), nil
		},
		ObjectNameFunc: func(obj runtime.Object) (string, error) {
			acc, err := meta.Accessor(obj)
			if err != nil {
				return "", err
			}
			return acc.GetName(), nil
		},
		PredicateFunc: func(label labels.Selector, field fields.Selector) storage.SelectionPredicate {
			return storage.SelectionPredicate{
				Label:    label,
				Field:    field,
				GetAttrs: objectAttrs,
			}
		},
		EnableGarbageCollection: true,
		CreateStrategy:          strat,
		UpdateStrategy:          strat,
		DeleteStrategy:          strat,
		TableConvertor:          rest.NewDefaultTableConvertor(gvr.GroupResource()),
		Storage: genericregistry.DryRunnableStorage{
			Storage: mem,
			Codec:   codec,
		},
	}

	statusCopy := *st
	statusStrat := strat
	statusStrat.statusOnly = true
	statusCopy.UpdateStrategy = statusStrat
	return st, &statusREST{store: &statusCopy}
}

type statusREST struct {
	store *genericregistry.Store
}

func (r *statusREST) New() runtime.Object { return r.store.NewFunc() }
func (r *statusREST) Destroy()            {}
func (r *statusREST) Get(ctx context.Context, name string, options *metav1.GetOptions) (runtime.Object, error) {
	return r.store.Get(ctx, name, options)
}
func (r *statusREST) Update(ctx context.Context, name string, objInfo rest.UpdatedObjectInfo, createValidation rest.ValidateObjectFunc, updateValidation rest.ValidateObjectUpdateFunc, forceAllowCreate bool, options *metav1.UpdateOptions) (runtime.Object, bool, error) {
	return r.store.Update(ctx, name, objInfo, createValidation, updateValidation, false, options)
}

type workerPoolScaleREST struct {
	store *genericregistry.Store
}

func (r *workerPoolScaleREST) New() runtime.Object   { return &autoscalingv1.Scale{} }
func (r *workerPoolScaleREST) Destroy()              {}
func (r *workerPoolScaleREST) NamespaceScoped() bool { return true }
func (r *workerPoolScaleREST) GroupVersionKind(_ schema.GroupVersion) schema.GroupVersionKind {
	return autoscalingv1.SchemeGroupVersion.WithKind("Scale")
}

func scaleFromWorkerPool(wp *atev1.WorkerPool) *autoscalingv1.Scale {
	return &autoscalingv1.Scale{
		ObjectMeta: metav1.ObjectMeta{
			Name:              wp.Name,
			Namespace:         wp.Namespace,
			UID:               wp.UID,
			ResourceVersion:   wp.ResourceVersion,
			CreationTimestamp: wp.CreationTimestamp,
		},
		Spec: autoscalingv1.ScaleSpec{
			Replicas: wp.Spec.Replicas,
		},
		Status: autoscalingv1.ScaleStatus{
			Replicas: wp.Spec.Replicas,
		},
	}
}

func (r *workerPoolScaleREST) Get(ctx context.Context, name string, options *metav1.GetOptions) (runtime.Object, error) {
	obj, err := r.store.Get(ctx, name, options)
	if err != nil {
		return nil, err
	}
	return scaleFromWorkerPool(obj.(*atev1.WorkerPool)), nil
}

func (r *workerPoolScaleREST) Update(ctx context.Context, name string, objInfo rest.UpdatedObjectInfo, _ rest.ValidateObjectFunc, _ rest.ValidateObjectUpdateFunc, _ bool, options *metav1.UpdateOptions) (runtime.Object, bool, error) {
	wpObj, err := r.store.Get(ctx, name, &metav1.GetOptions{})
	if err != nil {
		return nil, false, err
	}
	wp := wpObj.(*atev1.WorkerPool)
	newScaleObj, err := objInfo.UpdatedObject(ctx, scaleFromWorkerPool(wp))
	if err != nil {
		return nil, false, err
	}
	newScale, ok := newScaleObj.(*autoscalingv1.Scale)
	if !ok {
		return nil, false, fmt.Errorf("expected *autoscalingv1.Scale, got %T", newScaleObj)
	}
	updatedObj, created, err := r.store.Update(ctx, name, rest.DefaultUpdatedObjectInfo(wp, func(_ context.Context, newObj, _ runtime.Object) (runtime.Object, error) {
		cp := newObj.(*atev1.WorkerPool).DeepCopy()
		cp.Spec.Replicas = newScale.Spec.Replicas
		return cp, nil
	}), rest.ValidateAllObjectFunc, rest.ValidateAllObjectUpdateFunc, false, options)
	if err != nil {
		return nil, false, err
	}
	return scaleFromWorkerPool(updatedObj.(*atev1.WorkerPool)), created, nil
}

func newK8sScheme() (*runtime.Scheme, serializer.CodecFactory) {
	scheme := runtime.NewScheme()
	_ = corev1.AddToScheme(scheme)
	_ = appsv1.AddToScheme(scheme)
	_ = autoscalingv1.AddToScheme(scheme)
	_ = networkingv1.AddToScheme(scheme)
	_ = certificatesv1.AddToScheme(scheme)
	_ = coordinationv1.AddToScheme(scheme)
	_ = discoveryv1.AddToScheme(scheme)
	_ = eventsv1.AddToScheme(scheme)
	_ = storagev1.AddToScheme(scheme)
	_ = atev1.AddToScheme(scheme)
	metav1.AddToGroupVersion(scheme, schema.GroupVersion{Version: "v1"})
	// Register internal-version aliases pointing to the same Go types so
	// genericapiserver's fieldmanager can convert external <-> __internal.
	for gvk, typ := range scheme.AllKnownTypes() {
		if gvk.Version == runtime.APIVersionInternal {
			continue
		}
		if obj, ok := reflect.New(typ).Interface().(runtime.Object); ok {
			internalGVK := schema.GroupVersionKind{Group: gvk.Group, Version: runtime.APIVersionInternal, Kind: gvk.Kind}
			if !scheme.Recognizes(internalGVK) {
				scheme.AddKnownTypeWithName(internalGVK, obj)
			}
		}
	}
	return scheme, serializer.NewCodecFactory(scheme)
}

type resDef struct {
	plural     string
	singular   string
	namespaced bool
	hasStatus  bool
	newObj     func() runtime.Object
	newList    func() runtime.Object
}

func buildRealK8sAPIServer(hub *memStorageHub) (http.Handler, *runtime.Scheme, error) {
	scheme, codecs := newK8sScheme()
	jsonInfo, ok := runtime.SerializerInfoForMediaType(codecs.SupportedMediaTypes(), runtime.ContentTypeJSON)
	if !ok {
		return nil, nil, fmt.Errorf("json serializer not found")
	}

	cfg := genericapiserver.NewConfig(codecs)
	cfg.ExternalAddress = "10.96.0.1:443"
	cfg.EnableDiscovery = true
	cfg.EnableIndex = false
	cfg.EnableProfiling = false
	cfg.EnableMetrics = false
	cfg.EffectiveVersion = compatibility.DefaultBuildEffectiveVersion()
	cfg.Authorization.Authorizer = authorizerfactory.NewAlwaysAllowAuthorizer()
	cfg.Authentication.Authenticator = authenticator.RequestFunc(func(_ *http.Request) (*authenticator.Response, bool, error) {
		return &authenticator.Response{
			User: &user.DefaultInfo{Name: "system:admin", Groups: []string{"system:masters"}},
		}, true, nil
	})
	cfg.LoopbackClientConfig = &restclient.Config{Host: "https://10.96.0.1:443"}
	namer := openapi.NewDefinitionNamer(scheme)
	cfg.OpenAPIV3Config = genericapiserver.DefaultOpenAPIV3Config(
		func(_ common.ReferenceCallback) map[string]common.OpenAPIDefinition {
			defs := map[string]common.OpenAPIDefinition{}
			for gvk, typ := range scheme.AllKnownTypes() {
				if gvk.Version == runtime.APIVersionInternal {
					continue
				}
				def := common.OpenAPIDefinition{
					Schema: openapispec.Schema{
						SchemaProps: openapispec.SchemaProps{
							Type:                 []string{"object"},
							AdditionalProperties: &openapispec.SchemaOrBool{Allows: true},
						},
						VendorExtensible: openapispec.VendorExtensible{
							Extensions: openapispec.Extensions{
								"x-kubernetes-preserve-unknown-fields": true,
								"x-kubernetes-group-version-kind": []any{
									map[string]any{
										"group":   gvk.Group,
										"version": gvk.Version,
										"kind":    gvk.Kind,
									},
								},
							},
						},
					},
				}
				goName := typ.PkgPath() + "." + typ.Name()
				canonical := openapiutil.GetCanonicalTypeName(reflect.New(typ).Interface())
				friendly, _ := namer.GetDefinitionName(goName)
				defs[goName] = def
				defs[canonical] = def
				defs[friendly] = def
			}
			return defs
		},
		namer,
	)
	cfg.FlowControl = nil

	completed := cfg.Complete(nil)
	srv, err := completed.New("k8ssim-apiserver", genericapiserver.NewEmptyDelegate())
	if err != nil {
		return nil, nil, fmt.Errorf("create genericapiserver: %w", err)
	}

	installGroup := func(gv schema.GroupVersion, defs []resDef, legacy bool) error {
		codec := codecs.CodecForVersions(jsonInfo.Serializer, jsonInfo.Serializer, gv, gv)
		storageMap := map[string]rest.Storage{}
		for _, d := range defs {
			st, statusSt := makeStore(scheme, codec, hub, gv.WithResource(d.plural), d.singular, d.namespaced, d.newObj, d.newList)
			storageMap[d.plural] = st
			if d.hasStatus {
				storageMap[d.plural+"/status"] = statusSt
			}
			if gv == atev1.SchemeGroupVersion && d.plural == "workerpools" {
				storageMap[d.plural+"/scale"] = &workerPoolScaleREST{store: st}
			}
		}
		info := genericapiserver.NewDefaultAPIGroupInfo(gv.Group, scheme, metav1.ParameterCodec, codecs)
		info.VersionedResourcesStorageMap[gv.Version] = storageMap
		if legacy {
			return srv.InstallLegacyAPIGroup("/api", &info)
		}
		return srv.InstallAPIGroup(&info)
	}

	if err := installGroup(schema.GroupVersion{Group: "", Version: "v1"}, []resDef{
		{"pods", "pod", true, true, func() runtime.Object { return &corev1.Pod{} }, func() runtime.Object { return &corev1.PodList{} }},
		{"secrets", "secret", true, false, func() runtime.Object { return &corev1.Secret{} }, func() runtime.Object { return &corev1.SecretList{} }},
		{"configmaps", "configmap", true, false, func() runtime.Object { return &corev1.ConfigMap{} }, func() runtime.Object { return &corev1.ConfigMapList{} }},
		{"services", "service", true, true, func() runtime.Object { return &corev1.Service{} }, func() runtime.Object { return &corev1.ServiceList{} }},
		{"serviceaccounts", "serviceaccount", true, false, func() runtime.Object { return &corev1.ServiceAccount{} }, func() runtime.Object { return &corev1.ServiceAccountList{} }},
		{"events", "event", true, false, func() runtime.Object { return &corev1.Event{} }, func() runtime.Object { return &corev1.EventList{} }},
		{"namespaces", "namespace", false, true, func() runtime.Object { return &corev1.Namespace{} }, func() runtime.Object { return &corev1.NamespaceList{} }},
		{"nodes", "node", false, true, func() runtime.Object { return &corev1.Node{} }, func() runtime.Object { return &corev1.NodeList{} }},
	}, true); err != nil {
		return nil, nil, err
	}

	if err := installGroup(appsv1.SchemeGroupVersion, []resDef{
		{"deployments", "deployment", true, true, func() runtime.Object { return &appsv1.Deployment{} }, func() runtime.Object { return &appsv1.DeploymentList{} }},
		{"replicasets", "replicaset", true, true, func() runtime.Object { return &appsv1.ReplicaSet{} }, func() runtime.Object { return &appsv1.ReplicaSetList{} }},
		{"statefulsets", "statefulset", true, true, func() runtime.Object { return &appsv1.StatefulSet{} }, func() runtime.Object { return &appsv1.StatefulSetList{} }},
		{"daemonsets", "daemonset", true, true, func() runtime.Object { return &appsv1.DaemonSet{} }, func() runtime.Object { return &appsv1.DaemonSetList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(networkingv1.SchemeGroupVersion, []resDef{
		{"networkpolicies", "networkpolicy", true, false, func() runtime.Object { return &networkingv1.NetworkPolicy{} }, func() runtime.Object { return &networkingv1.NetworkPolicyList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(certificatesv1.SchemeGroupVersion, []resDef{
		{"clustertrustbundles", "clustertrustbundle", false, false, func() runtime.Object { return &certificatesv1.ClusterTrustBundle{} }, func() runtime.Object { return &certificatesv1.ClusterTrustBundleList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(coordinationv1.SchemeGroupVersion, []resDef{
		{"leases", "lease", true, false, func() runtime.Object { return &coordinationv1.Lease{} }, func() runtime.Object { return &coordinationv1.LeaseList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(discoveryv1.SchemeGroupVersion, []resDef{
		{"endpointslices", "endpointslice", true, false, func() runtime.Object { return &discoveryv1.EndpointSlice{} }, func() runtime.Object { return &discoveryv1.EndpointSliceList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(eventsv1.SchemeGroupVersion, []resDef{
		{"events", "event", true, false, func() runtime.Object { return &eventsv1.Event{} }, func() runtime.Object { return &eventsv1.EventList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(storagev1.SchemeGroupVersion, []resDef{
		{"storageclasses", "storageclass", false, false, func() runtime.Object { return &storagev1.StorageClass{} }, func() runtime.Object { return &storagev1.StorageClassList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(atev1.SchemeGroupVersion, []resDef{
		{"workerpools", "workerpool", true, true, func() runtime.Object { return &atev1.WorkerPool{} }, func() runtime.Object { return &atev1.WorkerPoolList{} }},
		{"sandboxconfigs", "sandboxconfig", false, true, func() runtime.Object { return &atev1.SandboxConfig{} }, func() runtime.Object { return &atev1.SandboxConfigList{} }},
		{"csidriverconfigs", "csidriverconfig", false, false, func() runtime.Object { return &atev1.CSIDriverConfig{} }, func() runtime.Object { return &atev1.CSIDriverConfigList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	return srv.Handler, scheme, nil
}
