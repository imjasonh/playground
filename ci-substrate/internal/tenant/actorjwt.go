package tenant

import (
	"context"
	"errors"
	"fmt"
	"strings"

	"go.ate.dev/substrate/pkg/oidcjwt"
)

// ActorIdentity is the verified Substrate actor identity carried by an
// Actor JWT (the actor.ate.dev claim).
type ActorIdentity struct {
	Atespace  string `json:"atespace"`
	ActorName string `json:"actorName"`
	ActorUID  string `json:"actorUID"`
}

// ActorJWTConfig configures verification of Substrate Actor JWTs against
// ate-idp-server's OpenID Connect discovery document and JWKS endpoint.
type ActorJWTConfig struct {
	// Issuer is the trusted iss URL, e.g. "https://idp.ate-system.svc".
	Issuer string
	// Audience is the expected aud value, e.g. "cas.ci-substrate.svc.cluster.local".
	Audience string
	// CAFile is the PEM bundle verifying the issuer's TLS certificate (the
	// servicedns.podcert.ate.dev/identity ClusterTrustBundle in-cluster).
	CAFile string
}

// ActorJWTVerifier verifies Substrate-issued Actor JWTs using Substrate's
// public go.ate.dev/substrate/pkg/oidcjwt verifier, which handles OpenID
// Connect discovery, JWKS key rotation, and CA bundle reloads.
type ActorJWTVerifier struct {
	inner *oidcjwt.Verifier
}

// NewActorJWTVerifier returns a verifier for Substrate Actor JWTs.
func NewActorJWTVerifier(ctx context.Context, cfg ActorJWTConfig) (*ActorJWTVerifier, error) {
	issuer := strings.TrimRight(strings.TrimSpace(cfg.Issuer), "/")
	if issuer == "" || cfg.Audience == "" {
		return nil, errors.New("tenant: actor JWT Issuer and Audience are required")
	}
	inner, err := oidcjwt.New(ctx, oidcjwt.Config{
		Issuer:       issuer,
		IssuerCAFile: cfg.CAFile,
		Audiences:    []string{cfg.Audience},
	})
	if err != nil {
		return nil, fmt.Errorf("tenant: actor JWT verifier: %w", err)
	}
	return &ActorJWTVerifier{inner: inner}, nil
}

// Verify parses and cryptographically verifies a Substrate Actor JWT. Only
// tokens speaking for the actor itself (KindActor) are accepted;
// worker-for-actor tokens are rejected. Transient OIDC discovery or JWKS
// fetch errors wrap oidcjwt.ErrSigningKeysUnavailable.
func (v *ActorJWTVerifier) Verify(ctx context.Context, raw string) (*ActorIdentity, error) {
	claims, err := v.inner.Verify(ctx, raw)
	if err != nil {
		return nil, err
	}
	if claims.Kind != oidcjwt.KindActor {
		return nil, fmt.Errorf("JWT kind %q is not an actor token", claims.Kind)
	}
	if claims.ActorClaims == nil || claims.ActorClaims.Atespace == "" || claims.ActorClaims.ActorName == "" || claims.ActorClaims.ActorUID == "" {
		return nil, errors.New("JWT missing actor.ate.dev claims")
	}
	return &ActorIdentity{
		Atespace:  claims.ActorClaims.Atespace,
		ActorName: claims.ActorClaims.ActorName,
		ActorUID:  claims.ActorClaims.ActorUID,
	}, nil
}
