module
public import OAI.Yamabe.Localization.DensityNaturality
import OAI.Yamabe.Localization.LimitVolume
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-!
Small energy bounds transfer to embedded charts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
venues Y F

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {C : Bundle Y SpinGaugeGroup} {z : Configuration X}
    (bundle : B.Regular ⊤) (bundle' : C.Regular ⊤)
    (smooth : B.SmoothConfig ⊤ z)
    {f : Y → X} (hf : Smooth ⊤ f) (hi : ∀ y, (diff f y).IsInvertible)
    (inj : Function.Injective f)
    {k : Y → SpinGaugeGroup} (hk : (B.pull f).SmoothBundleMap C ⊤ k)

include bundle bundle' smooth hf hi hk

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ
    F] in
theorem pull_mag (a : DensityComponent) (y : Y) :
    let q' := (q.pull f).frame (B.pull f).rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)
    let z' := (B.pull f).act C k (Configuration.pull f z)
    a.mag q' C z' y = a.mag q B z (f y) := by
  intro q' z'
  have zf : (B.pull f).SmoothConfig ⊤ (Configuration.pull f z) :=
    smooth.pull (hf.of_le le_top) (bundle.of_le le_top)
  exact (a.mag_act (bundle.pull hf) bundle' zf (hk y) (r := q') (q := q.pull f) rfl).trans
    (a.mag_pull bundle smooth hf hi y)

include inj

theorem pull_smallEnergy
    {s : Set X} {L ε : ℝ} (h : SmallEnergyOn q B z L ε s)
    (sub : range f ⊆ s) :
    let q' := (q.pull f).frame (B.pull f).rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)
    let z' := (B.pull f).act C k (Configuration.pull f z)
    SmallEnergyOn q' C z' L ε univ := by
  intro q' z'
  have mag (a : DensityComponent) (y : Y) : a.mag q' C z' y = a.mag q B z (f y) :=
    pull_mag bundle bundle' smooth hf hi hk a y
  have metric : q'.metric = q.metric.pull f :=
    Equation.metric_frameW.trans Equation.metric_pullW
  refine DensityComponent.smallEnergy_of_bound (fun y _ => ?_) ?_
  · rw [mag]
    exact h.spin _ (sub (mem_range_self y))
  intro a K hK _
  have d : a.den q' C z' = a.den q B z ∘ f := by
    funext y
    rw [Function.comp_apply, DensityComponent.den, DensityComponent.den, mag]
  rw [d, metric]
  refine le_trans (le_of_eq ?_) (a.bound h (f '' K) (hK.image hf.continuous)
    ((image_subset_range _ _).trans sub))
  rcases K.eq_empty_or_nonempty with rfl | ⟨y,_⟩
  · simp
  have dim := (hi y).choose.toLinearEquiv.finrank_eq
  have cov := (cov_pull q.metric hf dim inj).mono (subset_univ K) hK.measurableSet
  rw [cov.integral_image]
  simp only [one_smul, Function.comp_apply]

end Yamabe.Localization.Seam.Frontier

end

end OAI
