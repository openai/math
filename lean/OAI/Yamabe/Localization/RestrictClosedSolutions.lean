module

public import OAI.Yamabe.Localization.SeamHolonomy
public import OAI.Yamabe.CountTransfer.GluedEquations
public import OAI.Yamabe.TorusCap.Marking.Restriction
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Localization.CapEnergyBounds
import OAI.Yamabe.TorusCap.Boundary.CollarLink
import OAI.Yamabe.Manifolds.Tube.Differential

/-!
Restriction of a solution on the closed manifold to the collar and cap, with the estimates
needed for gluing.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Marking Set
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

section
venues X EX
venues Y EY
variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {C : Bundle Y SpinGaugeGroup} {z : Configuration X}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Restrict a smooth solution. -/
private theorem restricts (hq : q.RegularBackground B.rotationBundle) (hB : B.Regular ⊤)
    (hC : C.Regular ⊤)
    (hz : B.SmoothConfig ⊤ z) (hsol : q.operator B z = 0)
    {f : Y → X} (hf : Smooth ⊤ f) (hi : ∀ x, (diff f x).IsInvertible)
    {k} (hk : (B.pull f).SmoothBundleMap C ⊤ k) :
    let w := (B.pull f).act C k (Configuration.pull f z)
    let q' := (q.pull f).frame (B.pull f).rotationBundle C.rotationBundle (SpinGaugeGroup.rot ∘ k)
    C.SmoothConfig ⊤ w ∧ q'.operator C w = 0 := by
  dsimp only
  have hp := hB.pull hf
  have hs := hz.pull (hf.of_le le_top) (hB.of_le le_top)
  constructor
  · exact hs.act (hp.of_le le_top) (hC.of_le le_top) (hk.of_le le_top)
  · have hqp : (q.pull f).RegularBackground (B.pull f).rotationBundle :=
      hq.pull hf hi (hB.push SpinGaugeGroup.rot)
    rw [Equation.operator_frame hqp (hp.of_le le_top) (hC.of_le le_top) (hk.of_le le_top)
          (fun x => Bundle.SmoothConfigWithin.of_le (hs x) le_top),
        Equation.operator_pull (hf.of_le le_top) hi (hB.of_le le_top)
          (fun x => Bundle.SmoothConfigWithin.of_le (hz x) le_top), hsol]
    exact Output.act_zero _
end

variable {L δ : ℝ} {s : CountTransfer} {p : FillingSide} {t : TorusAngles}
  {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} {B : Bundle (s.filling p) SpinGaugeGroup}
  {v : DiskBundle → SpinGaugeGroup} {u : s.exterior → SpinGaugeGroup} {fr : ℝ × Tor3 → SpinGaugeGroup}

theorem collar_width (hs : s.Compatible) (p : FillingSide) : (s.glue p).tube.width = 1 / 4 := by
  rw [← (s.glue p).leftTube_width, hs.left_collar, hs.width]

theorem closed_sight (hs : s.Compatible) (hf : s.Matching p t e B v u fr)
    {z : Configuration (s.filling p)} (hz : B.SmoothConfig ⊤ z) (hsol : (s.equation p).operator B z = 0)
    (hd : SmallEnergyOn (s.equation p) B z L δ ((s.glue p).tube.range ∪ range (s.glue p).right)) :
    CapAndCollarData L (s.slope p) t δ (cutConfig (s.glue p).tube ⟨B, fr⟩ z)
      (restriction (s.glue p).right B v z) := by
  have hr := hf.glueReady hs
  obtain ⟨hsm, he⟩ := restricts hr.validEquation hr.bundle.whole.regular_bundle hr.bundle.right.regular_bundle hz hsol
    hr.glue.smooth_right hr.glue.invertible_right hr.bundle.regular_right_map
  refine ⟨?_, ?_, hsm, ?_, ?_⟩
  · exact ⟨s.filling p, (s.glue p).tube, ⟨B, fr⟩, s.equation p, z,
      ⟨hr.glue.tube, hr.bundle.whole, hr.validEquation, hr.equation_on_collar⟩,
      (s.glue p).tube_side, collar_width hs p, hz, hsol,
      hd.mono le_rfl le_rfl subset_union_left, rfl⟩
  · rw [← hs.right_collar p]
    exact without_expected_type cutConfig_right hr.glue hr.bundle z
  · rw [← hf.rightEq hs]
    exact he
  · rw [← hf.rightEq hs]
    exact without_expected_type SmallEnergyOn.right (b := s.bundleGluing p t e B v u fr) hd hr hz subset_union_right

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
