module

public import OAI.Yamabe.Polarization.LabelChange
public import OAI.Yamabe.CountTransfer.Matching
public import OAI.Yamabe.CountTransfer.Compatibility
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
Toral adjustments of the two frames transport a compatible sector identification to a
different axial label.
-/

namespace OAI

noncomputable section

namespace Yamabe.Polarization

open Manifolds Monopole TorusCap Set Filter Topology

variable {s : CountTransfer} {p : FillingSide} {t t' : TorusAngles}
  {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
  {u : s.exterior → SpinGaugeGroup} {fr : ℝ × Tor3 → SpinGaugeGroup}

/-- Twisting the fit by gauges on a thickening of the exterior and the cap.
The input equation says the two twists differ by the change of belt on the
overlap. -/
private theorem adjust_frames (hs : s.Compatible) (hf : s.Matching p t e B v u fr)
    (ht : DiagonalTorus.gauge t'.diag ^ (s.slope p).multiplicity = GaugeGroup.z)
    {L : s.filling p → SpinGaugeGroup} {R : DiskBundle → SpinGaugeGroup}
    (hl : B.SmoothBundleMapOn B ⊤ L (range (s.glue p).left ∪ (s.glue p).tube.range)) (hr : Smooth ⊤ R)
    (rl : ∀ x, SpinGaugeGroup.rot (L x) = 1) (rr : ∀ x, SpinGaugeGroup.rot (R x) = 1)
    (h : ∀ z ∈ (s.glue p).rightTube.domain, R ((s.glue p).rightTube.embedding z) * v ((s.glue p).rightTube.embedding z) =
      labelChange (s.slope p) t t' z.2 * v ((s.glue p).rightTube.embedding z) * L ((s.glue p).tube.embedding z)) :
    ∃ fr', s.Matching p t' e B (fun d => R d * v d) (fun y => u y * L ((s.glue p).left y)) fr' := by
  have hg := hs.glue p
  have ho := hf.compatible
  refine ⟨fun z => (L ((s.glue p).tube.embedding z))⁻¹ * fr z, ?_, ?_⟩
  · refine ⟨ho.left, ?_, ⟨ho.whole.regular_bundle, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hs.right_collar p]
      exact DiskBundle.ok_B ht
    · exact (hl.inv.pull hg.tube.smoothOn (fun z hz => Or.inr ⟨z, hz, rfl⟩)).act ho.whole.smooth_frame
    · exact ho.regular_left_map.mul (Bundle.smoothBundleMapOn_univ.mp (hl.pull hg.smooth_left.smoothOn (fun x _ => Or.inl ⟨x, rfl⟩)))
    · exact (Bundle.smoothFrame_one.mpr hr).smoothBundleMap.mul ho.regular_right_map
    · intro z hz
      dsimp only [CountTransfer.bundleGluing]
      have eq : (s.glue p).left ((s.glue p).leftTube.embedding z) = (s.glue p).tube.embedding z :=
        (s.glue p).left_eq hz
      rw [eq, mul_assoc, mul_inv_cancel_left]
      exact ho.left_frame z hz
    · intro z hz
      dsimp only [CountTransfer.bundleGluing]
      rw [h z hz, mul_assoc, mul_inv_cancel_left, mul_assoc]
      exact (congrArg (labelChange (s.slope p) t t' z.2 * ·) (ho.right_frame z hz)).trans
        (labelChange_mul_frame (s.slope p) t t' z)
  · refine Eq.trans ?_ hf.rot
    -- Explicit common values for unchanged data (for kernel replay).
    apply BundleGluing.ext
    · exact Eq.refl (e.push SpinGaugeGroup.rot)
    · exact (DiskBundle.push_B_rot (s.slope p) t').trans (DiskBundle.push_B_rot (s.slope p) t).symm
    · apply FramedBundle.ext
      · exact Eq.refl (B.push SpinGaugeGroup.rot)
      funext z
      simp [CountTransfer.bundleGluing, rl]
    · funext y
      simp [CountTransfer.bundleGluing, rl]
    · funext d
      simp [CountTransfer.bundleGluing, rr]

/-- The precise twisting statement used to construct compatible J's. The maps
`a` and `b` split the identity clutch on the seam
(and the whole right collar). Apply `delta` to get diagonal
gauges, and transport the one on the left to a bundle gauge using the punctured
frame `f`. This left twist is smooth at `x` since `a` vanishes nearby. -/
public theorem transport_matching (hs : s.Compatible) (hfit : s.Matching p t e B v u fr)
    (ht : DiagonalTorus.gauge t.diag ^ (s.slope p).multiplicity = GaugeGroup.z)
    (ht' : DiagonalTorus.gauge t'.diag ^ (s.slope p).multiplicity = GaugeGroup.z)
    {x : s.filling p} {f : s.filling p → SpinGaugeGroup} (hf : B.SmoothFrameOn ⊤ f {x}ᶜ)
    (hdiag : ∀ d, ∃ k l, v d * f ((s.glue p).right d) = SpinGaugeGroup.proj (k, DiagonalTorus.gauge l))
    {a : s.filling p → Tor3} {b : DiskBundle → Tor3}
    (ha : SmoothOn ⊤ a (range (s.glue p).left ∪ (s.glue p).tube.range)) (hb : Smooth ⊤ b)
    (hx : ∀ᶠ y in 𝓝 x, a y = 0)
    (hd : ∀ z ∈ (s.glue p).rightTube.domain, b ((s.glue p).rightTube.embedding z) - a ((s.glue p).tube.embedding z) = z.2) :
    let L y := f y * labelChange (s.slope p) t t' (a y) * (f y)⁻¹
    ∃ fr', s.Matching p t' e B (fun d => labelChange (s.slope p) t t' (b d) * v d)
      (fun y => u y * L ((s.glue p).left y)) fr' := by
  intro L
  refine adjust_frames hs hfit ht' ?_ ((smooth_labelChange ht ht').comp hb) ?_ (fun _ => rot_labelChange ..) ?_
  · intro y hy
    by_cases he : y = x
    · subst y
      refine Bundle.SmoothBundleMapWithin.congr_of_eventuallyEq_of_mem Bundle.smoothBundleMapWithin_one ?_ hy
      filter_upwards [hx.filter_mono nhdsWithin_le_nhds] with y hy
      simp [L, hy, labelChange_zero]
    have hfy := hf.smoothFrameAt (isOpen_compl_singleton.mem_nhds he)
    exact (hfy.smoothFrameWithin.mul ((smooth_labelChange ht ht').comp_smoothWithin (ha y hy))).mul_inv hfy.smoothFrameWithin
  · intro y
    simp [L, rot_labelChange]
  · intro z hz
    let d := (s.glue p).rightTube.embedding z
    let y := (s.glue p).tube.embedding z
    have comm := commute_labelChange (s.slope p) t t' (a y) (hdiag d)
    have eq : (s.glue p).right d = y := (s.glue p).right_eq hz
    rw [eq] at comm
    change labelChange _ _ _ (b d) * v d = _ * L y
    rw [show b d = z.2 + a y from sub_eq_iff_eq_add.mp (hd z hz), labelChange_add ht ht']
    rw [mul_assoc, mul_assoc]
    refine congrArg (labelChange (s.slope p) t t' z.2 * ·) ?_
    change labelChange _ _ _ _ * v d = v d * (f y * _ * _)
    rw [← mul_assoc, ← mul_assoc, comm.eq, mul_assoc, mul_inv_cancel_right]

end Yamabe.Polarization

end

end OAI
