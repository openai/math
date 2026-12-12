module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.CountTransfer.PolarizedMatching
import OAI.Yamabe.Polarization.FrameChange
import OAI.Yamabe.Polarization.DiskBundle
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Polarization.ToralFrame
import OAI.Yamabe.Polarization.TorusSplitting
import OAI.Yamabe.Polarization.PunctureExtension
import OAI.Yamabe.Polarization.LabelTransport
import OAI.Yamabe.TorusCap.Slope.SlopeRoots

/-!
On a filling homeomorphic to the four-sphere, construct a global polarization compatible
with the cap and sector frames for all labels.
-/

namespace OAI

namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap Polarization RoundSphere Set Filter Topology Index.GaugeSign

private theorem exists_point_off_cap {L R X : Type} (g : Glue L R X Tor3) :
    ∃ x, x ∉ range g.right := by
  obtain ⟨a, ap, ah⟩ := exists_between g.tube.width_pos
  let z := (-a, (0 : Tor3))
  have hz : z ∈ g.tube.domain := by
    rw [Tube.mem_domain, Tube.span, g.tube_side]
    exact ⟨neg_lt_neg ah, (neg_lt_zero.mpr ap).trans g.tube.width_pos⟩
  exact ⟨g.tube.embedding z, fun e => not_le.mpr (neg_lt_zero.mpr ap)
    (g.rightTube_dom.mp ((g.tube_mem_right hz).mp e)).2⟩

/-- On a glued bundle it suffices to have right seam compatibility
and formulas for the polarizations on the two pieces. -/
private theorem compatibleOnGluing {L R X Y : Type} [TopologicalSpace L] [Space L]
    [TopologicalSpace R] [Space R] [TopologicalSpace X] [Space X]
    [TopologicalSpace Y] [Space Y] {g : Glue L R X Y} (hg : g.Regular)
    {b : BundleGluing L R X Y SpinGaugeGroup} (hb : b.Compatible g)
    {exteriorPolarization PR P} (hp : IsPolarization b.whole.bundle P) (hr : StandardOnSeam g.rightTube b.right PR)
    (hu : ∀ z, exteriorPolarization z = changeFrame (b.identifyLeft z) (P (g.left z)))
    (hv : ∀ d, PR d = changeFrame (b.identifyRight d) (P (g.right d))) :
    CompatibleOnGluing g b exteriorPolarization PR P := by
  have whole (y) : P (g.tube.centralSlice y) = changeFrame (b.whole.frame (0, y)) reference := by
    have h := hr.seam y
    rw [hv, g.right_mid, ← hb.right_frame _ (g.rightTube.centralSlice_domain y), changeFrame_mul] at h
    have e := congrArg (changeFrame (b.identifyRight (g.rightTube.centralSlice y))⁻¹) h
    rw [changeFrame_inv] at e
    exact e.trans (changeFrame_inv ..)
  refine ⟨⟨?_, fun y => ?_⟩, hr, ⟨hp, whole⟩, hu, hv⟩
  · rw [funext hu]
    exact hp.transport hg.smooth_left hb.regular_left_map
  · rw [hu, g.left_mid, whole, ← hb.left_frame _ (g.leftTube.centralSlice_domain y)]
    exact (changeFrame_mul ..).symm

variable {s : CountTransfer} {p : FillingSide} {t : TorusAngles} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup}
  {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}

/-- Repackage fit, marking and J compatibility. -/
private theorem construct_matching (hs : s.Compatible) {v₀} (hm : s.Mark p B v₀) {u fr}
    (hf : s.Matching p t e B v u fr) {exteriorPolarization P} (hp : IsPolarization B P)
    (hu : ∀ z, exteriorPolarization z = changeFrame (u z) (P ((s.glue p).left z)))
    (hv : ∀ d, changeFrame (v d) (P ((s.glue p).right d)) = reference) :
    StandardOnSeam s.exteriorCollar e exteriorPolarization ∧ s.Mark p B v ∧ s.PolarizedMatching p t e B v exteriorPolarization P := by
  have hr : StandardOnSeam (s.glue p).rightTube (DiskBundle.framedSpinBundle (s.slope p) t) (fun _ => reference) := by
    rw [hs.right_collar p]
    exact standardOnSeam_diskBundle ..
  have g := compatibleOnGluing (hs.glue p) hf.compatible hp hr hu (fun d => (hv d).symm)
  refine ⟨?_, ⟨hm.toClosedBundle, hm.charge, hf.compatible.regular_right_map, ?_⟩, u, fr, hf, g⟩
  · rw [← hs.left_collar p]
    exact g.left
  · exact congrFun (congrArg BundleGluing.identifyRight hf.rot)

/-- Given a fit for one label of the slope, choose polarizations on
the exterior and filling which lift that fit and admit fits for all
the other labels of the slope. The statement concerns fits at the
level of the marking, not the choice of gluing witness (`u` and `fr`). -/
public theorem Compatible.exists_global_polarization (hs : s.Compatible)
    (hx : TopologicalSphere (s.filling p)) (ht : t ∈ (s.slope p).labels)
    (hm : s.Mark p B v) (hf : s.AdmitsMatching p t e B v) :
    ∃ exteriorPolarization P, StandardOnSeam s.exteriorCollar e exteriorPolarization ∧ IsPolarization B P ∧ s.PolarizedMatching p t e B v exteriorPolarization P ∧
      ∀ t' ∈ (s.slope p).labels, ∃ v', s.Mark p B v' ∧ s.PolarizedMatching p t' e B v' exteriorPolarization P := by
  obtain ⟨u, fr, hfit⟩ := hf
  have hg := hs.glue p
  obtain ⟨x, off⟩ := exists_point_off_cap (s.glue p)
  obtain ⟨a, b, ha, hb, ax, ab⟩ := torus_split hg hx off
  obtain ⟨f, ff, diag⟩ := exists_toral_frame hg hx off hm.regular_bundle hm.isMark.sm

  -- Extend J over the center, modifying it only where a = 0,
  -- off the cap; then take it over to the exterior.
  let n := (range (s.glue p).right)ᶜ ∩ {y | a y = 0}
  have hn : n ∈ 𝓝 x := inter_mem (hg.closed_right.isOpen_compl.mem_nhds off) ax
  obtain ⟨P, hp, pn⟩ := extend_across_puncture hm.regular_bundle ff hn
  let exteriorPolarization z := changeFrame (u z) (P ((s.glue p).left z))
  have hv (d) : changeFrame (v d) (P ((s.glue p).right d)) = reference := by
    obtain ⟨_, _, hd⟩ := diag d
    rw [pn _ (fun h => h.1 (mem_range_self d)), ← changeFrame_mul, hd]
    exact changeFrame_spinDiag ..
  obtain ⟨hL, _, hJ⟩ := construct_matching hs hm hfit hp (exteriorPolarization := exteriorPolarization) (fun _ => rfl) hv
  refine ⟨exteriorPolarization, P, hL, hp, hJ, fun t' ht' => ?_⟩

  -- Twist to fit at a different label.
  obtain ⟨fr', hf'⟩ := transport_matching hs hfit (Slope.root_labels ht) (Slope.root_labels ht')
    ff diag ha hb ax ab
  have turn_delta (z) : changeFrame (labelChange (s.slope p) t t' z) reference = reference := by
    obtain ⟨d, hd⟩ := labelChange_diag (s.slope p) t t' z
    rw [hd]
    exact changeFrame_spinDiag ..
  have inv (y) : changeFrame (f y * labelChange (s.slope p) t t' (a y) * (f y)⁻¹) (P y) = P y := by
    by_cases h : y ∈ n
    · rw [show a y = 0 from h.2, labelChange_zero, mul_one, mul_inv_cancel, changeFrame_one]
    · rw [pn y h, changeFrame_mul, changeFrame_inv, changeFrame_mul, turn_delta]
  refine ⟨_, (construct_matching hs hm hf' hp ?_ ?_).2⟩
  · intro z
    rw [changeFrame_mul, inv]
  · intro d
    rw [changeFrame_mul, hv, turn_delta]

end Yamabe.CountTransfer

end OAI
