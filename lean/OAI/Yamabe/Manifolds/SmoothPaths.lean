module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.HalfSpaceChart
import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Basic

namespace OAI

/-!
# Smooth paths

HasBoundaryCharts-manifolds admit local contractions. Smooth path connectivity follows from connectivity.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds
open Filter Set Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section
omit [Model X E]
variable {n : ℕ∞} {x : X}

/-- Shrink a half-chart to a convex slice. -/
private theorem shrink_chart {f : X → E} {g : E → X} {t : Set E}
    (h : LocalInverseWithin n f g univ t x) (ht : Convex ℝ t) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ u ⊆ s ∧
      ∃ c : Set E, Convex ℝ c ∧ MapsTo f u c ∧ MapsTo g c u ∧
        LeftInvOn g f u ∧ SmoothOn n f u ∧ SmoothOn n g c := by
  have hev : ∀ᶠ y in 𝓝 x, y ∈ s ∧ f y ∈ t ∧ g (f y) = y ∧ SmoothAt n f y := by
    rw [← nhdsWithin_univ x] at hs ⊢
    filter_upwards [hs, h.maps, h.left, h.smoothWithin.eventually] with y h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨w, hw, hwo, hx⟩ := mem_nhds_iff.mp hev
  have hws : ∀ y ∈ w, y ∈ s ∧ f y ∈ t ∧ g (f y) = y ∧ SmoothAt n f y :=
    fun _ hy => hw hy
  have hev' : ∀ᶠ z in 𝓝[t] (f x), g z ∈ w ∧ f (g z) = z ∧ SmoothWithin n g t z := by
    have : w ∈ 𝓝 (g (f x)) := by rw [(hws x hx).2.2.1]; exact hwo.mem_nhds hx
    exact Eventually.and (h.inv_smoothWithin.continuousWithinAt this) (h.right.and h.inv_smoothWithin.eventually)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev'
  let b := Metric.ball (f x) r
  have hcb : ∀ z ∈ b ∩ t, g z ∈ w ∧ f (g z) = z ∧ SmoothWithin n g t z := fun _ hz => hb hz
  refine ⟨w ∩ f ⁻¹' b, ?_, ⟨hx, Metric.mem_ball_self hr⟩, fun y hy => (hws _ hy.1).1,
    b ∩ t, (convex_ball _ _).inter ht, fun y hy => ⟨hy.2, (hws _ hy.1).2.1⟩, ?_,
    fun y hy => (hws _ hy.1).2.2.1, fun y hy => (hws _ hy.1).2.2.2.smoothWithin,
    fun z hz => (hcb _ hz).2.2.mono inter_subset_right⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (hwo.mem_nhds hy.1)
      ((hws _ hy.1).2.2.2.continuousAt (Metric.isOpen_ball.mem_nhds hy.2))
  · intro z hz
    refine ⟨(hcb _ hz).1, ?_⟩
    rw [mem_preimage, (hcb _ hz).2.1]
    exact hz.1
end

/-- Smoothly concatenate two paths (reparametrize with a sitting interval). -/
private theorem path_trans {s : Set X} {n : ℕ∞} {x y z : X}
    (h : ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ s)
    (k : ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = y ∧ γ 1 = z ∧ ∀ t, γ t ∈ s) :
    ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = x ∧ γ 1 = z ∧ ∀ t, γ t ∈ s := by
  obtain ⟨f, hf, hf0, hf1, hfs⟩ := h
  obtain ⟨g, hg, hg0, hg1, hgs⟩ := k
  let a (t : ℝ) := Real.smoothTransition (3 * t)
  let b (t : ℝ) := Real.smoothTransition (3 * t - 2)
  have ha : Smooth n a := smooth_iff.mpr (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hb : Smooth n b := smooth_iff.mpr (Real.smoothTransition.contDiff.comp (by fun_prop))
  let γ (t : ℝ) := if t < 2 / 3 then f (a t) else g (b t)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases h : t < 2 / 3
    · refine (hf.comp ha t).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with w hw
      exact ite_eq_left hw
    refine (hg.comp hb t).congr_of_eventuallyEq ?_
    have : 1 / 3 < t := by linarith
    filter_upwards [lt_mem_nhds this] with w hw
    change γ w = g (b w)
    unfold γ
    split
    · have ha1 : a w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hb0 : b w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [ha1, hb0, hf1, hg0]
    · rfl
  · norm_num [γ, a, Real.smoothTransition.zero, hf0]
  · norm_num [γ, b, Real.smoothTransition.one, hg1]
  · intro t
    unfold γ
    split
    · exact hfs _
    · exact hgs _

/-- Local strong deformation retract to a point. -/
theorem BoundaryChartAt.exists_contract {n : ℕ∞} {x : X} (hx : BoundaryChartAt n x) {s : Set X}
    (hs : s ∈ 𝓝 x) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ u ⊆ s ∧
      ∃ γ : X × ℝ → X, SmoothOn n γ (u ×ˢ univ) ∧
        (∀ y ∈ u, γ (y, 0) = x) ∧ (∀ y ∈ u, γ (y, 1) = y) ∧
        MapsTo γ (u ×ˢ univ) u ∧ (∀ t, γ (x, t) = x) := by
  obtain ⟨f, g, L, h⟩ := hx
  obtain ⟨u, hu, hxu, hus, c, hc, hfu, hgc, hfg, hf, hg⟩ :=
    shrink_chart h (convex_halfSpace_ge L.isLinear 0) hs
  let step := Real.smoothTransition
  let line : E × ℝ → E := fun p => (1 - step p.2) • f x + step p.2 • p.1
  have hl : Smooth n line := by
    apply smooth_iff.mpr
    have : ContDiff ℝ n step := Real.smoothTransition.contDiff
    unfold line
    fun_prop
  let hline : X × ℝ → E := fun p => line (f p.1, p.2)
  have hls : SmoothOn n hline (u ×ˢ univ) :=
    hl.smoothOn.comp ((hf.comp smoothOn_fst fun _ hp => hp.1).prodMk smoothOn_snd) (mapsTo_univ ..)
  have hm : MapsTo hline (u ×ˢ univ) c :=
    fun p hp => hc (hfu hxu) (hfu hp.1)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel ..)
  refine ⟨u, hu, hxu, hus, g ∘ hline, hg.comp hls hm, ?_, ?_, hgc.comp hm, ?_⟩
  · intro y hy
    simp [hline, line, step, Real.smoothTransition.zero, hfg hxu]
  · intro y hy
    simp [hline, line, step, Real.smoothTransition.one, hfg hy]
  · intro t
    simp [hline, line, ← add_smul, hfg hxu]

/-- Smooth path in an open connected set. -/
theorem exists_smooth_path_in (n : ℕ∞) {s : Set X} (ho : IsOpen s) (hs : IsPreconnected s)
    (h : ∀ x ∈ s, BoundaryChartAt n x) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ s := by
  refine hs.induction₂ (fun x y => ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ s)
    ?_ (fun _ _ _ _ _ _ => path_trans) ?_ hx hy
  · intro x hx
    obtain ⟨u, hu, hxu, hus, g, hg, h0, h1, hm, _⟩ :=
      (h _ hx).exists_contract (ho.mem_nhds hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu)] with y hy
    have him : MapsTo (fun t : ℝ => (y, t)) univ (u ×ˢ univ) := fun _ ht => ⟨hy, ht⟩
    exact ⟨fun t => g (y, t), smoothOn_univ.mp (hg.comp (smoothOn_const.prodMk smoothOn_id) him),
      h0 y hy, h1 y hy, fun t => hus (hm ⟨hy, mem_univ t⟩)⟩
  · rintro x y _ _ ⟨g, hg, h0, h1, hm⟩
    have : Smooth n (fun t : ℝ => 1 - t) := smooth_iff.mpr (by fun_prop)
    exact ⟨fun t => g (1 - t), hg.comp this, by simp [h1], by simp [h0], fun _ => hm _⟩

/-- Smooth path between two points. -/
theorem exists_smooth_path (n : ℕ∞) [HasBoundaryCharts X n] [PreconnectedSpace X] (x y : X) :
    ∃ γ : ℝ → X, Smooth n γ ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨g, hg, h0, h1, _⟩ := exists_smooth_path_in n isOpen_univ isPreconnected_univ
    (fun x _ => HasBoundaryCharts.chart x) (mem_univ x) (mem_univ y)
  exact ⟨g, hg, h0, h1⟩

end Yamabe.Manifolds

end

end OAI
