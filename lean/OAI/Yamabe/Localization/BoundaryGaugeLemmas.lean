module

public import OAI.Yamabe.Localization.CollarGluingDef

namespace OAI

/-!
# Steps of the patching theorem

* **Patch.** use extension-sense compactness (`Extended`):
  limit bundle composed out of local gauges, with smooth solution.
* **Stabilize.** Over a compact region, identify all sufficiently-late
  slices to the limit bundle, with a prescribed behavior on the boundary
  (`Trivializes`).
* **Return.** Use a fixed late slice to see an actual limit on the fixed
  bundle (`RelativeGaugeLimit`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch.BoundaryCompactness

open Manifolds Monopole Set Filter

venues X E
variable {I : Type}

/-- A limit bundle across the cloud. The last two entries D w
are over the cloud: D restricts on each finite leaf literally to B,
w restricts literally to z i.

Intended for a family z defined everywhere, with every member a tame solution;
in UH we reduce to this by changing z on an ultrafilter-null set.
-/
structure Extended (U : Ultrafilter I) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : I → Configuration X)
    (D : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup) (w : Configuration (FilterLimit U.toFilter × X)) : Prop where
  good : D.Regular ⊤
  rot : D.rotationBundle = B.rotationBundle.pull Prod.snd
  smooth : D.SmoothConfig ⊤ w
  solves : q.operator (D.pull (Prod.mk .limitPoint)) (w ∘ Prod.mk .limitPoint) = 0
  bun : ∀ i, D.pull (Prod.mk (.at i)) = B
  configuration : ∀ i, w ∘ Prod.mk (.at i) = z i

/-- The gauge g on D, near (.miss, K), identifies it with
its limit bundle. On the boundary g restricted to each finite leaf
is v i up to a fixed post-multiplier (composed *after* it). -/
structure Trivializes (U : Ultrafilter I) (D : Bundle (FilterLimit U.toFilter × X) SpinGaugeGroup)
    (v : I → X → SpinGaugeGroup) (K : Set X) (g : FilterLimit U.toFilter × X → SpinGaugeGroup) : Prop where
  ha : ∀ x ∈ K, D.SmoothBundleMapAt ((D.pull (Prod.mk .limitPoint)).pull Prod.snd) ⊤ g (.limitPoint, x)
  rot : ∀ a, SpinGaugeGroup.rot (g a) = 1
  boundary : ∀ x, ¬Inside x → ∀ i j, (g (.at j, x))⁻¹ * g (.at i, x) =
    (v j x)⁻¹ * v i x

/-- A fixed-bundle limit after gauges near K, with a prescribed restriction
to the boundary relative to the given local gauges. -/
def RelativeGaugeLimit (U : Ultrafilter I) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : I → Configuration X) (v : I → X → SpinGaugeGroup) (K : Set X) (j : I) : Prop :=
  ∃ W, IsOpen W ∧ K ⊆ W ∧
    ∃ u z₀, SmoothGaugeLimit U q B z u z₀ W ∧
      ∀ᶠ i in U, ∀ x ∈ W, ¬Inside x → u i x = (v j x)⁻¹ * v i x

end Yamabe.Localization.Seam.Patch.BoundaryCompactness

end

end

end OAI
