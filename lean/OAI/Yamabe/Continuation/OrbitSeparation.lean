module

public import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OAI

/-! Supporting function with a strict peak on a proper closed set. -/

noncomputable section

namespace Yamabe.Continuation.ResolventProbe.Saturation

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public theorem exists_gap_point [PreconnectedSpace X] {F : Set X} (hn : F.Nonempty)
    (hc : IsClosed F) (hp : F ≠ univ) :
    ∃ a ∈ F, F ∉ 𝓝 a := by
  by_contra! h
  have ho := isOpen_iff_mem_nhds.mpr h
  exact hp (IsClopen.eq_univ ⟨hc, ho⟩ hn)

private theorem der_nonzero {x b : E} (h : x ≠ b) :
    fderiv ℝ (fun y => ‖x - b‖ ^ 2 - ‖y - b‖ ^ 2 - ‖y - x‖ ^ 2) x ≠ 0 := by
  intro he
  have hd := hasFDerivAt_id (𝕜 := ℝ) x
  have he := ((((hd.sub_const b).norm_sq).const_sub (‖x - b‖ ^ 2)).sub
    (hd.sub_const x).norm_sq).fderiv.symm.trans he
  have := DFunLike.congr_fun he (x - b)
  simp [-map_sub, sub_eq_zero, h] at this

public theorem euclidean_peak [LocallyCompactSpace X]
    {F : Set X} (hc : IsClosed F) {a : X} (ha : a ∈ F) (hg : F ∉ 𝓝 a)
    (e : X → E) {U : Set X} (hU : IsOpen U) (haU : a ∈ U)
    (he : ContinuousOn e U) (hi : InjOn e U) :
    ∃ x ∈ F ∩ U, ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
      f (e x) = 0 ∧ fderiv ℝ f (e x) ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ F → y ≠ x → f (e y) < 0 := by
  obtain ⟨K, hK, hai, hKU⟩ := exists_compact_subset hU haU
  have hek := he.mono hKU
  have hgap : IsOpen (e '' (K \ interior K))ᶜ :=
    ((hK.diff isOpen_interior).image_of_continuousOn (hek.mono sdiff_subset)).isClosed.isOpen_compl
  have hag : e a ∈ (e '' (K \ interior K))ᶜ := by
    rintro ⟨y, ⟨hy, hy'⟩, heq⟩
    exact hy' (by rw [hi (hKU hy) haU heq]; exact hai)
  obtain ⟨r, hr, hrk⟩ := Metric.isOpen_iff.mp hgap _ hag

  have hb : ∃ b ∈ U, dist (e b) (e a) < r / 2 ∧ b ∉ F := by
    by_contra! h
    apply hg
    filter_upwards [hU.mem_nhds haU,
      (he.continuousAt (hU.mem_nhds haU)).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))]
      with b hb hb'
    exact h b hb hb'
  obtain ⟨b, hbU, hb, hbF⟩ := hb

  have hakf : a ∈ K ∩ F := ⟨interior_subset hai, ha⟩
  obtain ⟨x, ⟨hxk, hxf⟩, hx⟩ :=
    (hK.inter_right hc).exists_isMinOn ⟨a, hakf⟩
      ((continuous_id.dist (continuous_const (y := e b))).comp_continuousOn
        (hek.mono inter_subset_left))
  have hxi : x ∈ interior K := by
    have hl : dist (e x) (e a) < r := by
      refine lt_of_le_of_lt (dist_triangle _ (e b) _) ?_
      have hl' : dist (e x) (e b) ≤ dist (e b) (e a) :=
        le_trans (hx hakf) (dist_comm _ _).le
      linarith only [hl', hb]
    by_contra h
    exact hrk (Metric.mem_ball.mpr hl) ⟨x, ⟨hxk, h⟩, rfl⟩
  have hxu := hKU hxk
  have hne : e x ≠ e b := fun h => hbF ((hi hxu hbU h) ▸ hxf)

  refine ⟨x, ⟨hxf, hxu⟩, (fun y =>
    ‖e x - e b‖ ^ 2 - ‖y - e b‖ ^ 2 - ‖y - e x‖ ^ 2),
    ?_, by simp, der_nonzero hne, ?_⟩
  · exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sub
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  · filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hyk hyf hy
    apply sub_neg.mpr
    apply lt_of_le_of_lt (b := 0)
    · simp_rw [← dist_eq_norm]
      exact sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg (hx ⟨hyk, hyf⟩) _)
    · exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
        (fun h => hy (hi (hKU hyk) hxu h)))) _

@[expose] public def liftPoly (m t : ℝ) := 1 + t + m * t ^ 2

public theorem liftPoly_small (m : ℝ) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      |liftPoly m t| ≤ c ∧ (t < 0 → |liftPoly m t| < 1) := by
  have hcP : Continuous (liftPoly m) := by unfold liftPoly; fun_prop
  have hcQ : Continuous fun t => 1 + m * t := by fun_prop
  filter_upwards [
    (isOpen_lt hcP.abs continuous_const).mem_nhds
      (show |liftPoly m 0| < c by simpa [liftPoly] using hc),
    (isOpen_lt continuous_const hcP).mem_nhds
      (show 0 < liftPoly m 0 by simp [liftPoly]),
    (isOpen_lt continuous_const hcQ).mem_nhds
      (show 0 < 1 + m * 0 by simp)
    ] with t ht ht' ht''
  change |liftPoly m t| < c at ht
  refine ⟨ht.le, fun h => ?_⟩
  rw [abs_of_pos (show 0 < liftPoly m t from ht')]
  unfold liftPoly
  change 0 < 1 + m * t at ht''
  linear_combination mul_neg_of_neg_of_pos h ht''

public theorem exists_gain {k : ℕ} (v b : Fin k → E) (hv : ∀ i, ‖v i‖ = 1)
    {d : ℝ} (hd : 0 < d) :
    ∃ m : ℝ, ∀ i, 0 < ⟪v i, b i + m • d • v i⟫ := by
  have h : ∀ᶠ (m : ℝ) in atTop, ∀ i, 0 < ⟪v i, b i + m • d • v i⟫ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop (-⟪v i, b i⟫ / d)] with m hm
    rw [div_lt_iff₀ hd] at hm
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp hm
  exact h.exists

end Yamabe.Continuation.ResolventProbe.Saturation

end

end OAI
