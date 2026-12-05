module

public import OAI.Yamabe.Localization.DetectionBounds
public import OAI.Yamabe.Localization.InitialCore
public import OAI.Yamabe.Localization.CoreGeometry
public import OAI.Yamabe.TorusCap.Marking.Neighborhood

namespace OAI

set_option maxSynthPendingDepth 8
set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.Closed

open Manifolds Monopole TorusCap Set
open scoped Yamabe.NormedInstances

/-- For each closed surgery equation in a family of geometric inputs
with nominal depth `R`, we can deliver the protected calibrated homotopy
(for the pre-surgery manifold) or the unrestricted terminal island (for
the surgered manifold), respectively. -/
structure ClosedEstimates (A C η t₀ : ℝ) (coreModel : Holonomy.CoreModel) (R : ℝ) : Prop where
  opening {X : MeasuredManifold.{0} (Rn 4)} [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
    {o : Orientation X} {P : Bundle X SO4} {j : DiskBundle → X} {r : DiskBundle → SO4}
    {b : ℝ → HybridGeometry X} {q : ℝ → Equation X} {capFrame : ℝ → Solder DiskBundle E4} {ε t : ℝ → ℝ} {e : ℝ} :
    o.Regular → P.Regular ⊤ → Function.Injective j → Smooth ⊤ j → (P.pull j).SmoothBundleMap 1 ⊤ r →
    HybridGeometry.RegularFamily o b → Equation.RegularFamily P q →
    (∀ s, (b s).Bound A C) →
    (∀ s, (b s).AssociatedEquation o P (q s) A (t s)) →
    Continuous ε →
    (∀ s, ε s ∈ Ioc 0 (Real.exp (-1.01 * R))) →
    (∀ s, Energy.Small η (ε s) e (t s)) →
    Real.exp (-t 1) ≤ η * ε 1 →
    (∀ s, (b s).GeometricEstimates (HybridGeometry.torsionTolerance A) C (ε s) e) →
    (b 0).FullyCalibrated (HybridGeometry.torsionTolerance A) C (ε 0) e →
    (b 1).VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C (ε 1) e →
    (∀ s, Solder.rotate r (Solder.pull j (q s).solderForm) = capFrame s) →
    InitialSolution.InitialCore o (b 0) j (capFrame 0) →
    (∀ s < (3 / 4 : ℝ), t s = t₀) →
    (∀ s, Holonomy.CoreHolonomy coreModel R (s < (3 / 4 : ℝ)) o (b s) j (capFrame s)) →
    Nonempty (Marking.Opening o P j r (q 1))
  closing {X : MeasuredManifold.{0} (Rn 4)} [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
    {o : Orientation X} {P : Bundle X SO4} {b : HybridGeometry X} {q : Equation X} {ε t e : ℝ} :
    o.Regular → P.Regular ⊤ →
    b.Regular o → b.Bound A C → b.AssociatedEquation o P q A t →
    ε ∈ Ioc 0 (Real.exp (-1.01 * R)) →
    Energy.Small η ε e t → Real.exp (-t) ≤ η * ε →
    b.VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C ε e →
    EndpointConditions o P q

def HasClosedEstimates : Prop :=
  ∀ {A C L η : ℝ},
    Energy.EstimateConstants A C L η →
    ∀ (t₀ : ℝ) {coreModel : Holonomy.CoreModel}, coreModel.Regular →
      ∀ᶠ R in Filter.atTop, ClosedEstimates A C η t₀ coreModel R

end Yamabe.Localization.Closed

end

end OAI
