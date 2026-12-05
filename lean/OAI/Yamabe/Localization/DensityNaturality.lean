module
public import OAI.Yamabe.Localization.VanishingDensity
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

namespace OAI

/-! # Density covariance -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
namespace DensityComponent
variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}

venues Y F

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ
    F] in
lemma mag_pull (a : DensityComponent) (bundle : B.Regular ⊤)
    (smooth : B.SmoothConfig ⊤ z)
    {f : Y → X} (hf : Smooth ⊤ f) (hi : ∀ y, (diff f y).IsInvertible) (y : Y) :
    a.mag (q.pull f) (B.pull f) (Configuration.pull f z) y = a.mag q B z (f y) := by
  have hB : B.RegularAt 2 (f y) := bundle.of_le le_top _
  have hA : B.adjointGaugeBundle.SmoothConnectionAt 1 z.A (f y) := (smooth.of_le le_top _).A
  cases a
  · rfl
  · exact congrArg norm <| Equation.FplusWithin_pullW (q := q) (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hf.of_le le_top _) (mapsTo_univ _ _) (hi y) hB hA
  · exact congrArg norm <| Equation.FminusWithin_pullW (q := q) (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hf.of_le le_top _) (mapsTo_univ _ _) (hi y) hB hA

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
lemma mag_act (a : DensityComponent) {C : Bundle X SpinGaugeGroup}
    (bundle : B.Regular ⊤) (bundle' : C.Regular ⊤)
    (smooth : B.SmoothConfig ⊤ z) {k : X → SpinGaugeGroup} {x} (hk : B.SmoothBundleMapAt C ⊤ k x)
    {r : Equation X}
    (hθ : r.solderForm x = (SpinGaugeGroup.rotRep (k x)).toContinuousLinearMap ∘L q.solderForm x) :
    a.mag r C (B.act C k z) x = a.mag q B z x := by
  have hB : B.RegularAt 2 x := bundle.of_le le_top _
  have hC : C.RegularAt 2 x := bundle'.of_le le_top _
  have hA : B.adjointGaugeBundle.SmoothConnectionAt 1 z.A x := (smooth.of_le le_top _).A
  cases a
  · exact SpinGaugeGroup.norm_pos (k x) _
  · exact (congrArg norm <| Equation.FplusWithin_gaugeW (mem_univ x) uniqueDiffOnLeaves_univ hθ hB hC
      (hk.of_le le_top) hA).trans (SpinGaugeGroup.norm_selfDual _ _)
  · exact (congrArg norm <| Equation.FminusWithin_gaugeW (mem_univ x) uniqueDiffOnLeaves_univ hθ hB hC
      (hk.of_le le_top) hA).trans (SpinGaugeGroup.norm_antiSelfDual _ _)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
lemma mag_gauge (a : DensityComponent) (bundle : B.Regular ⊤)
    (smooth : B.SmoothConfig ⊤ z)
    {W : Set X} (ho : IsOpen W) {k : X → SpinGaugeGroup} (hk : B.GaugeOn B ⊤ k W) {x} (hx : x ∈ W) :
    a.mag q B (B.act B k z) x = a.mag q B z x := by
  apply a.mag_act bundle bundle smooth ((hk.smoothBundleMapOn _ hx).smoothBundleMapAt (ho.mem_nhds hx))
  have e : SpinGaugeGroup.rotRep (k x) = 1 :=
    (congrArg SO4.gl (hk.rotationBundle x hx)).trans (map_one _)
  rw [e]
  rfl

end DensityComponent

end Yamabe.Localization.Seam.Frontier

end

end OAI
