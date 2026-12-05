module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Monopole.Linearization
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Covariance of the linearization

These follow from covariance of the nonlinear equation by differentiation
in an affine family of configurations.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [RegularModel X ⊤] [RegularModel Y ⊤]
variable {s : Set X} {f : X → Y} {t : Set Y} {x : X}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Monopole.Equation

section Pull

variable {B : Bundle Y SpinGaugeGroup} {q : Equation Y} {z dz : Configuration Y}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem linearizationWithin_pullW (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 2 f s x) (hm : MapsTo f s t)
    (hi : (diffWithin f s x).IsInvertible)
    (hr : DifferentiableAt ℝ (q.prescription (f x)) (z.v (f x)))
    (hB : B.RegularWithin 2 t (f x)) (hz : B.SmoothConfigWithin 1 z t (f x)) (hd : B.configDifferences.SmoothSectionWithin 1 dz t (f x)) :
    (q.pullW f s).linearizationWithin (B.pull f) (z.pullW f s) (dz.pullW f s) s x =
      q.linearizationWithin B z dz t (f x) := by
  apply (hasDerivAt_operatorWithin_two hx hs (hB.pull hf hm) (q := q.pullW f s)
      (hz.pullWithin hx hs ht hf hm (hB.of_le (by decide))) (hd.configDifferences_pullWithin hx hs hf hm) hr).unique
  refine (hasDerivAt_operatorWithin_two (hm hx) ht hB hz hd hr).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [← Configuration.pullW_smul, ← Configuration.pullW_add]
  exact operatorWithin_pullW hx hs ht hf hm hi hB (hz.add (hd.const_smul u))

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem good_diff {B : Bundle X SpinGaugeGroup} {q : Equation X}
    (hq : q.RegularBackground B.rotationBundle)
    (x : X) (v : Spinor) : DifferentiableAt ℝ (q.prescription x) v :=
  ((smooth_iff.mp (hq.prescription.fiber_smooth (mem_univ x))).differentiable (by simp)) _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem linearization_pull (hf : Smooth 2 f) (hi : ∀ x, (diff f x).IsInvertible)
    (hq : q.RegularBackground B.rotationBundle) (hB : B.Regular 2) (hz : B.SmoothConfig 1 z) (hd : B.configDifferences.SmoothSection 1 dz) :
    (q.pull f).linearization (B.pull f) (z.pull f) (dz.pull f) = q.linearization B z dz ∘ f :=
  funext fun x => linearizationWithin_pullW (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf x) (mapsTo_univ _ _) (hi x)
    (good_diff hq _ _) (hB _) (hz _) (hd _)

end Pull

variable {B C : Bundle X SpinGaugeGroup} {k : X → SpinGaugeGroup} {q r : Equation X} {z dz : Configuration X}

section Frame

variable (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
  (hθ : r.solderForm x = (SpinGaugeGroup.rotRep (k x)).toContinuousLinearMap ∘L q.solderForm x)
  (hα : r.rotationConnection x = B.rotationBundle.gaugeWithin C.rotationBundle (SpinGaugeGroup.rot ∘ k) q.rotationConnection s x)
  (hr : r.prescription x = Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (SpinGaugeGroup.rot (k x)) (q.prescription x))
  (hrx : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x))
  (hdr : DifferentiableAt ℝ (q.prescription x) (z.v x))
  (hB : B.RegularWithin 2 s x) (hC : C.RegularWithin 2 s x) (hk : B.SmoothBundleMapWithin C 2 k s x)
  (hz : B.SmoothConfigWithin 1 z s x) (hd : B.configDifferences.SmoothSectionWithin 1 dz s x)
include hx hs hrx hdr hB hC hk hz hd

include hθ hα hr in
omit [FiniteDimensional ℝ E] in
theorem linearizationWithin_gaugeW :
    r.linearizationWithin C (B.actWithin C k z s) (dz.linAct k) s x =
      SpinGaugeGroup.out (k x) (q.linearizationWithin B z dz s x) := by
  have ht : DifferentiableAt ℝ (r.prescription x) ((B.actWithin C k z s).v x) := by
    rw [hr, hrx.rotate_eq]
    let w := SpinGaugeGroup.pos (k x) (z.v x)
    have hw : DifferentiableAt ℝ (q.prescription x) ((SpinGaugeGroup.pos (k x)).symm w) := by
      simpa [w] using hdr
    exact (SpinGaugeGroup.selfDual (k x)).differentiableAt.comp w <|
      hw.comp w (SpinGaugeGroup.pos (k x)).symm.differentiableAt
  apply (hasDerivAt_operatorWithin_two hx hs hC (hz.actWithin hx hs hB hC hk)
      (hd.linAct (hk.of_le (by decide))) ht).unique
  refine ((SpinGaugeGroup.out (k x)).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_operatorWithin_two hx hs hB hz hd hdr)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun u => ?_
  dsimp only [Function.comp_apply]
  rw [← Configuration.linAct_smul, ← Bundle.actWithin_add]
  exact operatorWithin_gaugeW hx hs hθ hα hrx hB hC hk hr (hz.add (hd.const_smul u))

omit [FiniteDimensional ℝ E] in
theorem linearizationWithin_frameW :
    (q.frameW B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k) s).linearizationWithin C (B.actWithin C k z s) (dz.linAct k) s x =
      SpinGaugeGroup.out (k x) (q.linearizationWithin B z dz s x) :=
  linearizationWithin_gaugeW hx hs rfl rfl rfl hrx hdr hB hC hk hz hd

omit [FiniteDimensional ℝ E] in
theorem linearizationWithin_actW (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ᶠ y in 𝓝[s] x, SpinGaugeGroup.rot (k y) = 1) :
    q.linearizationWithin C (B.actWithin C k z s) (dz.linAct k) s x =
      SpinGaugeGroup.out (k x) (q.linearizationWithin B z dz s x) :=
  have e := hr.self_of_nhdsWithin hx
  linearizationWithin_gaugeW hx hs (vertical_θ e) (vertical_α hx he hr) (vertical_prescription e)
    hrx hdr hB hC hk hz hd

end Frame

variable (hq : q.RegularBackground B.rotationBundle)
  (hB : B.Regular 2) (hC : C.Regular 2) (hk : B.SmoothBundleMap C 2 k)
  (hz : B.SmoothConfig 1 z) (hd : B.configDifferences.SmoothSection 1 dz)
include hq hB hC hk hz hd

omit [FiniteDimensional ℝ E] in
theorem linearization_frame :
    (q.frame B.rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)).linearization C (B.act C k z) (dz.linAct k) =
      (q.linearization B z dz).act k :=
  funext fun x => linearizationWithin_frameW (mem_univ x) uniqueDiffOnLeaves_univ
    (hq.prescription.eqv _ (mem_univ _)) (good_diff hq _ _)
    (hB x) (hC x) (hk x) (hz x) (hd x)

omit [FiniteDimensional ℝ E] in
theorem linearization_act (he : B.rotationBundle = C.rotationBundle)
    (hr : ∀ x, SpinGaugeGroup.rot (k x) = 1) :
    q.linearization C (B.act C k z) (dz.linAct k) = (q.linearization B z dz).act k :=
  funext fun x => linearizationWithin_actW (mem_univ x) uniqueDiffOnLeaves_univ
    (hq.prescription.eqv _ (mem_univ _)) (good_diff hq _ _)
    (hB x) (hC x) (hk x) (hz x) (hd x) he (Eventually.of_forall hr)

end Monopole.Equation
end Yamabe

end

end OAI
