module

public import OAI.Yamabe.Monopole.ConfigurationBundles

namespace OAI

/-!
# Symbol symmetries
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

variable {X : Type}

/-- Data of a symmetry at a point. -/
abbrev SymbolAction := (GaugeAlgebra →L[ℝ] GaugeAlgebra) × (Spinor →L[ℝ] Spinor)

/-- The pointwise action of a combined-group element on the gauge algebra
and on the positive spinor representation. -/
@[expose] def fiberAction : SpinGaugeGroup →* SymbolAction where
  toFun x := ((SpinGaugeGroup.adGauge x).toContinuousLinearMap, (SpinGaugeGroup.pos x).toContinuousLinearMap)
  map_one' := by simp only [map_one]; rfl
  map_mul' x y := by simp only [map_mul]; rfl

/-- Symbol symmetry data associated to a gauge. -/
@[expose] def sectionAction : (X → SpinGaugeGroup) →* (X → SymbolAction) where
  toFun u x := fiberAction (u x)
  map_one' := funext fun _ => map_one fiberAction
  map_mul' f g := funext fun x => map_mul fiberAction (f x) (g x)

/-- Predicate on symmetry data: smooth as bundle endomorphisms and respects
the spinor quaternionic structure. -/
structure IsSymbolSymmetry [TopologicalSpace X] [Space X] (B : Bundle X SpinGaugeGroup)
    (p : X → SymbolAction) : Prop where
  ga : (B.gaugeAlgebraBundle.hom B.gaugeAlgebraBundle).SmoothSection ⊤ fun x => (p x).1
  plus : (B.positiveSpinors.hom B.positiveSpinors).SmoothSection ⊤ fun x => (p x).2
  comm (x : X) (q : ℍ) : Commute (p x).2 (Spinor.scalar q)

end
end Yamabe.Index.GaugeSign

end OAI
