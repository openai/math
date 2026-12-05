module
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.Configurations
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

namespace OAI

/-! # Spinless flatness is functorial -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Manifolds Monopole Set
open scoped Yamabe.NormedInstances

venues X E
venues Y F

/-- Smooth and spinless flat at one point. -/
structure SpinlessFlatAt (B : Bundle X SpinGaugeGroup) (z : Configuration X) (x : X) : Prop where
  smooth : B.SmoothConfigAt ⊤ z x
  spin : z.v x = 0
  flat : B.adjointGaugeBundle.curvature z.A x = 0

variable {B C : Bundle X SpinGaugeGroup} {z : Configuration X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma SpinlessFlatAt.pull {f : Y → X} {y : Y}
    (h : SpinlessFlatAt B z (f y)) (hf : SmoothAt ⊤ f y) (hb : B.Regular ⊤) :
    SpinlessFlatAt (B.pull f) (Configuration.pull f z) y := by
  refine ⟨h.smooth.pull (hf.of_le le_top) (hb.of_le le_top _), h.spin, ?_⟩
  rw [Bundle.adjointGaugeBundle_pull, show (Configuration.pull f z).A = Connection.pullWithin f univ z.A from rfl, Bundle.curvature]
  have b2 : B.adjointGaugeBundle.Regular 2 := (hb.push SpinGaugeGroup.adj).of_le le_top
  refine Eq.trans (Bundle.curvatureWithin_pullWithin (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
      (hf.of_le le_top) (mapsTo_univ _ _) (b2 _) (h.smooth.A.of_le le_top)) ?_
  change Alternating.pull _ (B.adjointGaugeBundle.curvature z.A (f y)) = 0
  simp [h.flat]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
lemma SpinlessFlatAt.act {x : X} (h : SpinlessFlatAt B z x)
    (hb : B.Regular ⊤) (hc : C.Regular ⊤) {k : X → SpinGaugeGroup}
    (hk : B.SmoothBundleMap C ⊤ k) :
    SpinlessFlatAt C (B.act C k z) x := by
  refine ⟨h.smooth.act (hb.of_le le_top _) (hc.of_le le_top _) (hk.of_le le_top _), ?_, ?_⟩
  · change SpinGaugeGroup.pos (k x) (z.v x) = 0
    rw [h.spin, map_zero]
  · refine Eq.trans (Bundle.curvatureWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ
      ((hb.push SpinGaugeGroup.adj).of_le le_top _) ((hc.push SpinGaugeGroup.adj).of_le le_top _)
      (h.smooth.A.of_le le_top) ((hk.push SpinGaugeGroup.adj).of_le le_top _)) ?_
    change Alternating.map _ (B.adjointGaugeBundle.curvature z.A x) = 0
    simp [h.flat]

end Yamabe.Localization.Seam.Frontier

end

end OAI
