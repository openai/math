module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticSpec
public import OAI.NumberTheory.Transcendence.Modularity.EC.AV

/-!
# Compatibility with Weierstrass curves

`EC`: Mathlib elliptic Weierstrass curves. (`EC` bundles the typeclass.)
`e.agp`: the Weierstrass equation as an actual scheme.
`e.affineEquiv`: the point group agrees with Mathlib's.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Modularity

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

class WeierstrassBridge : Prop where
  curve (E : EC qbar) : EllipticCurve E.agp
  j_eq (E : EC qbar) : jInvariant E.agp = E.j
  coverage (A : AGp (Sp qbar)) : EllipticCurve A → ∃ E : EC qbar, Nonempty (E.agp ≅ A)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
