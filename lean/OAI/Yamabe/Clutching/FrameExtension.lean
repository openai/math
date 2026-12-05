module
public import OAI.Yamabe.Manifolds.FramedBundle.Basic
public import OAI.Yamabe.Manifolds.Lie.Structure
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace OAI

/-!
# Extending a frame from half a tube

Given a frame on the positive half tube and some reference frame on the full
tube, we extend the given frame to the full tube. Reduce to Lie-group-valued
maps by the reference frame. Divide by values at time zero. Then near time
zero we can take log of the given map. Use half-line extension for vector-valued
functions followed by exp. The result extends the given map near time zero,
so glue with the given map on the positive half tube.
-/

public section

noncomputable section

open Set Filter Topology

namespace Yamabe.Clutching.MarkedFillings.SeamGluing

open Yamabe.Manifolds

set_option maxSynthPendingDepth 8
set_option autoImplicit false

variable {A B X Y G : Type*} [TopologicalSpace Y] [Space Y] [CompactSpace Y]
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {g : Glue A B X Y} {f : ℝ × Y → G}

private theorem clip {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ → ℝ, Smooth ⊤ c ∧ c =ᶠ[𝓝 0] id ∧ MapsTo c (Ici 0) (Icc 0 r) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun t => b t * t, .of_contDiff (b.contDiff.mul contDiff_id), ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with t ht
    simp [ht]
  · intro t (ht : 0 ≤ t)
    refine ⟨mul_nonneg b.nonneg ht, ?_⟩
    rcases le_total t r with h|h
    · exact (mul_le_of_le_one_left ht b.le_one).trans h
    · have hb : b t = 0 := b.zero_of_le_dist (by simpa [abs_of_nonneg ht] using h)
      simp [hb, hr.le]

private theorem clip_tube
    (s : Set (ℝ × Y)) (hs : ∀ y, s ∈ 𝓝[g.rightTube.domain] (0,y)) :
    ∃ p : ℝ × Y → ℝ × Y, Smooth ⊤ p ∧ (∀ y, p =ᶠ[𝓝 (0,y)] id) ∧
      MapsTo p (Ici 0 ×ˢ univ) (g.rightTube.domain ∩ s) := by
  obtain ⟨r, hr, hrw, h⟩ := g.rightTube.strip_of_nhds hs
  obtain ⟨c, hc, hc0, hcr⟩ := clip hr
  refine ⟨fun z => (c z.1, z.2), (hc.comp smooth_id.fst).prodMk smooth_id.snd, fun y => ?_, ?_⟩
  · have hf : Tendsto Prod.fst (𝓝 (0,y)) (𝓝 (0:ℝ)) := continuous_fst.continuousAt
    filter_upwards [hf.eventually hc0] with z hz
    exact Prod.ext hz rfl
  · intro z hz
    obtain ⟨hn,hb⟩ := hcr hz.1
    have hm : (c z.1, z.2) ∈ g.rightTube.domain := by
      rw [Tube.mem_domain, Tube.span, g.rightTube_side]
      exact ⟨hn, hb.trans_lt hrw⟩
    exact ⟨hm, h _ hm (by simpa [abs_of_nonneg hn] using hb)⟩

variable (seeley : ∀ F : ℝ × Y → Lie G, SmoothOn ⊤ F (Ici 0 ×ˢ univ) →
  ∃ F', Smooth ⊤ F' ∧ EqOn F' F (Ici 0 ×ˢ univ))
include seeley

private theorem extend_seam (hf : SmoothOn ⊤ f g.rightTube.domain) (hf0 : ∀ y, f (0,y) = 1) :
    ∃ k : ℝ × Y → G, Smooth ⊤ k ∧ ∀ y, k =ᶠ[𝓝[g.rightTube.domain] (0,y)] f := by
  let s : Set (ℝ × Y) :=
    {z | SmoothAt ⊤ (Lie.log G) (f z) ∧ Lie.exp G (Lie.log G (f z)) = f z}
  have hs (y) : s ∈ 𝓝[g.rightTube.domain] (0,y) := by
    have ht : Tendsto f (𝓝[g.rightTube.domain] (0,y)) (𝓝 1) := by
      rw [← hf0 y]
      exact hf.continuousOn _ (g.rightTube.centralSlice_domain y)
    exact ht.eventually ((Lie.smoothAt_log G).eventually.and (Lie.exp_log_ee G))
  obtain ⟨p, hp, he, hm⟩ := clip_tube s hs
  have hlog : SmoothOn ⊤ (Lie.log G ∘ f) (g.rightTube.domain ∩ s) :=
    fun z hz => hz.2.1.comp_smoothWithin ((hf z hz.1).mono inter_subset_left)
  obtain ⟨F, hF, hFe⟩ := seeley _ (hlog.comp hp.smoothOn hm)
  refine ⟨Lie.exp G ∘ F, (Lie.smooth_exp G).comp hF, fun y => ?_⟩
  filter_upwards [(he y).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with z he hz
  have hz' : z ∈ Ici 0 ×ˢ (univ : Set Y) := ⟨(g.rightTube_dom.mp hz).2, trivial⟩
  calc
    Lie.exp G (F z) = f (p z) := by
      rw [hFe hz']
      exact (hm hz').2.2
    _ = f z := congrArg f he

private theorem extend_norm (hf : SmoothOn ⊤ f g.rightTube.domain) (hf0 : ∀ y, f (0,y) = 1) :
    ∃ k, SmoothOn ⊤ k g.tube.domain ∧ EqOn k f g.rightTube.domain := by
  classical
  obtain ⟨k, hk, he⟩ := extend_seam seeley hf hf0
  let l (z : ℝ × Y) := if z ∈ g.rightTube.domain then f z else k z
  have hl : EqOn l f g.rightTube.domain := fun z hz => ite_eq_left hz
  refine ⟨l, fun z hz => ?_, hl⟩
  rcases lt_trichotomy z.1 0 with hn | hz0 | hp
  · suffices l =ᶠ[𝓝 z] k from ((hk z).congr_of_eventuallyEq this).smoothWithin
    filter_upwards [continuousAt_fst.preimage_mem_nhds (Iio_mem_nhds hn)] with w hw
    exact ite_eq_right (fun h => not_le.mpr hw (g.rightTube_dom.mp h).2)
  · have he' : k =ᶠ[𝓝[g.rightTube.domain] z] f := by
      simpa [← hz0] using he z.2
    suffices l =ᶠ[𝓝 z] k from ((hk z).congr_of_eventuallyEq this).smoothWithin
    filter_upwards [eventually_nhdsWithin_iff.mp he'] with w hw
    by_cases h : w ∈ g.rightTube.domain
    · exact (hl h).trans (hw h).symm
    · exact ite_eq_right h
  · have hm : g.rightTube.domain ∈ 𝓝 z := by
      filter_upwards [g.isOpen_dom.mem_nhds hz,
        continuousAt_fst.preimage_mem_nhds (Ici_mem_nhds hp)] with w hw hn
      exact g.rightTube_dom.mpr ⟨hw,hn⟩
    exact ((hf.congr hl).smoothAt hm).smoothWithin

private theorem extend_group (hf : SmoothOn ⊤ f g.rightTube.domain) :
    ∃ k, SmoothOn ⊤ k g.tube.domain ∧ EqOn k f g.rightTube.domain := by
  let b (z : ℝ × Y) := f (0,z.2)
  have hb : Smooth ⊤ b :=
    smoothOn_univ.mp (hf.comp (smoothOn_const.prodMk smoothOn_id.snd) (fun _ _ => g.rightTube.centralSlice_domain _))
  obtain ⟨k,hk,he⟩ := extend_norm seeley (hf.gmul hb.ginv.smoothOn)
    (fun y => mul_inv_cancel (f (0,y)))
  refine ⟨_, hk.gmul hb.smoothOn, fun z hz => ?_⟩
  simpa using (congrArg (· * b z) (he hz))

theorem extend_frame (P : Bundle (ℝ × Y) G) (hf : P.SmoothFrameOn ⊤ f g.rightTube.domain)
    (href : ∃ b, P.SmoothFrameOn ⊤ b g.tube.domain) :
    ∃ k, P.SmoothFrameOn ⊤ k g.tube.domain ∧ EqOn k f g.rightTube.domain := by
  obtain ⟨b,hb⟩ := href
  have hb' : P.SmoothFrameOn ⊤ b g.rightTube.domain := hb.mono (fun z hz => (g.rightTube_dom.mp hz).1)
  obtain ⟨k,hk,he⟩ := extend_group seeley (hb'.inv_mul hf)
  exact ⟨_, hb.mul hk, fun z hz => by simpa using (congrArg (b z * ·) (he hz))⟩

/-- Combine with homotopy invariance to produce the reference frame. -/
theorem extend_by_homotopy (T : Bundle (ℝ × Y) G) (hf : T.SmoothFrameOn ⊤ f g.rightTube.domain)
    (pull : ∀ H : ℝ × (ℝ × Y) → ℝ × Y,
      SmoothOn ⊤ H (Icc 0 1 ×ˢ g.tube.domain) →
      MapsTo H (Icc 0 1 ×ˢ g.tube.domain) g.tube.domain →
      ∃ k, (T.pull fun z => H (0,z)).SmoothBundleMapOn (T.pull fun z => H (1,z)) ⊤ k g.tube.domain) :
    ∃ k, T.SmoothFrameOn ⊤ k g.tube.domain ∧ EqOn k f g.rightTube.domain := by
  apply extend_frame seeley T hf
  let H (p : ℝ × (ℝ × Y)) := (p.1 * p.2.1, p.2.2)
  have hs : Smooth ⊤ H := (smooth_id.fst.mul smooth_id.snd.fst).prodMk smooth_id.snd.snd
  have hm : MapsTo H (Icc 0 1 ×ˢ g.tube.domain) g.tube.domain := by
    rintro ⟨s,z⟩ ⟨⟨hs0,hs1⟩, (hz : z ∈ g.tube.domain)⟩
    rw [Tube.mem_domain, Tube.span, g.tube_side] at hz ⊢
    change -_ < s * z.1 ∧ _ < _
    rw [← abs_lt, abs_mul, abs_of_nonneg hs0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs1) (abs_lt.mpr hz)
  obtain ⟨k,hk⟩ := pull H hs.smoothOn hm
  let mid (z : ℝ × Y) := ((0:ℝ), z.2)
  have hmid : (T.pull mid).SmoothFrameOn ⊤ (f ∘ mid) g.tube.domain :=
    hf.pull (smoothOn_const.prodMk smoothOn_id.snd) (fun _ _ => g.rightTube.centralSlice_domain _)
  have he0 : (fun z => H (0,z)) = mid := by funext z; simp [H, mid]
  have he1 : (fun z => H (1,z)) = id := by funext z; simp [H]
  rw [he0, he1] at hk
  exact ⟨_, hk.act hmid⟩

end Yamabe.Clutching.MarkedFillings.SeamGluing

end

end

end OAI
