module

public import OAI.Yamabe.Sobolev.MixedDef
public import OAI.Yamabe.Manifolds.Bundle.LocalFrames

namespace OAI

/-!
# Mixed Sobolev regularity of principal bundle isomorphisms

Bundles over fixed base `X`, parameterized families of bundle isomorphisms.
-/

@[expose] public section

open Set
open scoped ENat
open Yamabe.Sobolev

namespace Yamabe.Manifolds.Bundle

variable {Z X G : Type}
  [TopologicalSpace Z] [Space Z]
  [TopologicalSpace X] [Space X]
  [TopologicalSpace G] [Space G] [Group G]

/-- Mixed regularity of `u`, a family of bundle maps `P → Q`.

Mixed Sobolev analogue of `SmoothBundleMapWithin`. `s` restricts the parameter variable as in `MixedRegularityWithin`. -/
structure MixedMapWithin (P Q : Bundle X G) (n : ℕ∞) (m : ℕ)
    (u : Z → X → G) (s : Set Z) (z : Z) (x : X) : Prop where
  frame : MixedRegularityWithin n m (fun w y => (Q.frame x y)⁻¹ * u w y * P.frame x y) s z x

abbrev MixedMap (P Q : Bundle X G) (n : ℕ∞) (m : ℕ)
    (u : Z → X → G) (z : Z) (x : X) : Prop :=
  P.MixedMapWithin Q n m u univ z x

attribute [jet_goal u 2] MixedMapWithin
attribute [jet_abbrev] MixedMap

end Yamabe.Manifolds.Bundle

end

end OAI
