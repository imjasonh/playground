package uatuk8s

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"path"
	"reflect"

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

type genericStrategy struct {
	runtime.ObjectTyper
	names.NameGenerator
	hub        *StorageHub
	namespaced bool
	statusOnly bool
}

func (s genericStrategy) NamespaceScoped() bool { return s.namespaced }

func (s genericStrategy) PrepareForCreate(_ context.Context, obj runtime.Object) {
	if acc, err := meta.Accessor(obj); err == nil {
		if acc.GetUID() == "" {
			acc.SetUID(s.hub.nextUID())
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
		// Preserve spec/metadata from old; keep status and updated managedFields from obj.
		newRV := newAcc.GetResourceVersion()
		if st, ok := newM["status"]; ok {
			oldM["status"] = st
		} else {
			delete(oldM, "status")
		}
		if newMeta, ok := newM["metadata"].(map[string]any); ok {
			if mf, ok := newMeta["managedFields"]; ok {
				if oldMeta, ok := oldM["metadata"].(map[string]any); ok {
					oldMeta["managedFields"] = mf
				}
			}
		}
		merged, _ := json.Marshal(oldM)
		// Clear obj before unmarshaling so omitted status fields are zeroed.
		reflect.ValueOf(obj).Elem().Set(reflect.Zero(reflect.TypeOf(obj).Elem()))
		_ = json.Unmarshal(merged, obj)
		if acc, err := meta.Accessor(obj); err == nil {
			if newRV != "" {
				acc.SetResourceVersion(newRV)
			} else {
				acc.SetResourceVersion(oldAcc.GetResourceVersion())
			}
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
	hub *StorageHub,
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
		hub:           hub,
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

// ResourceDef describes a Kubernetes resource registered on the simulated API server.
type ResourceDef struct {
	Plural       string
	Singular     string
	Namespaced   bool
	HasStatus    bool
	NewObj       func() runtime.Object
	NewList      func() runtime.Object
	Subresources func(store *genericregistry.Store) map[string]rest.Storage
}

// APIGroup describes an additional Kubernetes API group (such as custom CRDs)
// to install alongside the built-in Kubernetes groups.
type APIGroup struct {
	GroupVersion schema.GroupVersion
	AddToScheme  func(*runtime.Scheme) error
	Resources    []ResourceDef
}

type serverConfig struct {
	externalAddress string
	extraGroups     []APIGroup
}

// Option configures NewAPIServer.
type Option func(*serverConfig)

// WithExternalAddress sets the advertised API server address (default "10.96.0.1:443").
func WithExternalAddress(addr string) Option {
	return func(c *serverConfig) {
		c.externalAddress = addr
	}
}

// WithExtraGroup registers a custom API group and its resources on the API server.
func WithExtraGroup(g APIGroup) Option {
	return func(c *serverConfig) {
		c.extraGroups = append(c.extraGroups, g)
	}
}

func newK8sScheme(extraGroups []APIGroup) (*runtime.Scheme, serializer.CodecFactory, error) {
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
	for _, g := range extraGroups {
		if g.AddToScheme != nil {
			if err := g.AddToScheme(scheme); err != nil {
				return nil, serializer.CodecFactory{}, fmt.Errorf("add group %s to scheme: %w", g.GroupVersion, err)
			}
		}
	}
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
	return scheme, serializer.NewCodecFactory(scheme), nil
}

// NewAPIServer constructs a real k8s.io/apiserver GenericAPIServer backed by
// hub's deterministic in-memory storage, serving core Kubernetes API groups
// plus any extra groups passed via WithExtraGroup.
func NewAPIServer(hub *StorageHub, opts ...Option) (http.Handler, *runtime.Scheme, error) {
	scfg := serverConfig{
		externalAddress: "10.96.0.1:443",
	}
	for _, opt := range opts {
		opt(&scfg)
	}

	scheme, codecs, err := newK8sScheme(scfg.extraGroups)
	if err != nil {
		return nil, nil, err
	}
	jsonInfo, ok := runtime.SerializerInfoForMediaType(codecs.SupportedMediaTypes(), runtime.ContentTypeJSON)
	if !ok {
		return nil, nil, fmt.Errorf("json serializer not found")
	}

	cfg := genericapiserver.NewConfig(codecs)
	cfg.ExternalAddress = scfg.externalAddress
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
	cfg.LoopbackClientConfig = &restclient.Config{Host: "https://" + scfg.externalAddress}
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
	srv, err := completed.New("uatu-k8s-apiserver", genericapiserver.NewEmptyDelegate())
	if err != nil {
		return nil, nil, fmt.Errorf("create genericapiserver: %w", err)
	}

	installGroup := func(gv schema.GroupVersion, defs []ResourceDef, legacy bool) error {
		codec := codecs.CodecForVersions(jsonInfo.Serializer, jsonInfo.Serializer, gv, gv)
		storageMap := map[string]rest.Storage{}
		for _, d := range defs {
			st, statusSt := makeStore(scheme, codec, hub, gv.WithResource(d.Plural), d.Singular, d.Namespaced, d.NewObj, d.NewList)
			storageMap[d.Plural] = st
			if d.HasStatus {
				storageMap[d.Plural+"/status"] = statusSt
			}
			if d.Subresources != nil {
				for sub, subSt := range d.Subresources(st) {
					storageMap[d.Plural+"/"+sub] = subSt
				}
			}
		}
		info := genericapiserver.NewDefaultAPIGroupInfo(gv.Group, scheme, metav1.ParameterCodec, codecs)
		info.VersionedResourcesStorageMap[gv.Version] = storageMap
		if legacy {
			return srv.InstallLegacyAPIGroup("/api", &info)
		}
		return srv.InstallAPIGroup(&info)
	}

	if err := installGroup(schema.GroupVersion{Group: "", Version: "v1"}, []ResourceDef{
		{Plural: "pods", Singular: "pod", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &corev1.Pod{} }, NewList: func() runtime.Object { return &corev1.PodList{} }},
		{Plural: "secrets", Singular: "secret", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &corev1.Secret{} }, NewList: func() runtime.Object { return &corev1.SecretList{} }},
		{Plural: "configmaps", Singular: "configmap", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &corev1.ConfigMap{} }, NewList: func() runtime.Object { return &corev1.ConfigMapList{} }},
		{Plural: "services", Singular: "service", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &corev1.Service{} }, NewList: func() runtime.Object { return &corev1.ServiceList{} }},
		{Plural: "serviceaccounts", Singular: "serviceaccount", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &corev1.ServiceAccount{} }, NewList: func() runtime.Object { return &corev1.ServiceAccountList{} }},
		{Plural: "events", Singular: "event", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &corev1.Event{} }, NewList: func() runtime.Object { return &corev1.EventList{} }},
		{Plural: "namespaces", Singular: "namespace", Namespaced: false, HasStatus: true, NewObj: func() runtime.Object { return &corev1.Namespace{} }, NewList: func() runtime.Object { return &corev1.NamespaceList{} }},
		{Plural: "nodes", Singular: "node", Namespaced: false, HasStatus: true, NewObj: func() runtime.Object { return &corev1.Node{} }, NewList: func() runtime.Object { return &corev1.NodeList{} }},
	}, true); err != nil {
		return nil, nil, err
	}

	if err := installGroup(appsv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "deployments", Singular: "deployment", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &appsv1.Deployment{} }, NewList: func() runtime.Object { return &appsv1.DeploymentList{} }},
		{Plural: "replicasets", Singular: "replicaset", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &appsv1.ReplicaSet{} }, NewList: func() runtime.Object { return &appsv1.ReplicaSetList{} }},
		{Plural: "statefulsets", Singular: "statefulset", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &appsv1.StatefulSet{} }, NewList: func() runtime.Object { return &appsv1.StatefulSetList{} }},
		{Plural: "daemonsets", Singular: "daemonset", Namespaced: true, HasStatus: true, NewObj: func() runtime.Object { return &appsv1.DaemonSet{} }, NewList: func() runtime.Object { return &appsv1.DaemonSetList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(networkingv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "networkpolicies", Singular: "networkpolicy", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &networkingv1.NetworkPolicy{} }, NewList: func() runtime.Object { return &networkingv1.NetworkPolicyList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(certificatesv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "clustertrustbundles", Singular: "clustertrustbundle", Namespaced: false, HasStatus: false, NewObj: func() runtime.Object { return &certificatesv1.ClusterTrustBundle{} }, NewList: func() runtime.Object { return &certificatesv1.ClusterTrustBundleList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(coordinationv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "leases", Singular: "lease", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &coordinationv1.Lease{} }, NewList: func() runtime.Object { return &coordinationv1.LeaseList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(discoveryv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "endpointslices", Singular: "endpointslice", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &discoveryv1.EndpointSlice{} }, NewList: func() runtime.Object { return &discoveryv1.EndpointSliceList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(eventsv1.SchemeGroupVersion, []ResourceDef{
		{Plural: "events", Singular: "event", Namespaced: true, HasStatus: false, NewObj: func() runtime.Object { return &eventsv1.Event{} }, NewList: func() runtime.Object { return &eventsv1.EventList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	if err := installGroup(storagev1.SchemeGroupVersion, []ResourceDef{
		{Plural: "storageclasses", Singular: "storageclass", Namespaced: false, HasStatus: false, NewObj: func() runtime.Object { return &storagev1.StorageClass{} }, NewList: func() runtime.Object { return &storagev1.StorageClassList{} }},
	}, false); err != nil {
		return nil, nil, err
	}

	for _, g := range scfg.extraGroups {
		if err := installGroup(g.GroupVersion, g.Resources, false); err != nil {
			return nil, nil, err
		}
	}

	return srv.Handler, scheme, nil
}
