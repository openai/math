module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas

/-!
# Recession along a singleton reveal column
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}


def r (D : Canvas ι M Y) (v : M) (e : Vec ι) (t : ℝ) : Y :=
  D.shift t v (t • e) t e

def L (D : Canvas ι M Y) (v : M) (e : Vec ι) : Y :=
  limUnder atTop (D.r v e)

namespace Regular

open Langlands

private def p (a t : ℝ) := t / (a + t ^ 2)
private def q (a t : ℝ) := t ^ 2 / (a + t ^ 2)

private lemma q_lim {a : ℝ} (ha : 0 ≤ a) : Tendsto (q a) atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => a + t ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide))
  rw [← sub_zero 1]
  refine (((tendsto_const_nhds (x := a)).div_atTop ht).const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold q
  field_simp
  ring

private lemma p_lim {a : ℝ} (ha : 0 ≤ a) : Tendsto (p a) atTop (𝓝 0) := by
  refine ((q_lim ha).div_atTop tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change q a t / t = p a t
  unfold q p
  field_simp

variable (h : D.Regular) {e f : Vec ι}

include h

lemma r_pair (v w : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    pairing (D.r v e t) (D.r w f s) =
      t * s * pairing (D.T v (t • e)) (D.T w (s • f)) +
        t * s * ‖⟪e, f⟫_ℂ‖ ^ 2 *
        (1 - t ^ 2 / (‖v‖ ^ 2 + t ^ 2) - s ^ 2 / (‖w‖ ^ 2 + s ^ 2)) := by
  have hx := unit_scale_ne he ht
  have hy := unit_scale_ne hf hs
  rw [r, r, h.trans.expand ht.le hs.le ht.le hs.le hx hy he hf, h.trans.neg he hf,
    h.trans.mixed _ hx hf, h.trans.mixed _ hy he, unit_scale_norm he ht, unit_scale_norm hf hs,
    inner_scale_left, inner_scale_left, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hs.le, norm_inner_symm f e]
  ring

private lemma r_pair_same (v : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {d : ℝ} (hd : ⟪e, f⟫_ℂ = d) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    let a := ‖v‖ ^ 2
    pairing (D.r v e t) (D.r v f s) =
      p a t * p a s * (a ^ 2 * (1 + d ^ 2)) + q a t * q a s * (2 * a * d) := by
  dsimp only
  have hxy : ⟪t • e, s • f⟫_ℂ = ((t * (s * d) : ℝ) : ℂ) := by
    rw [inner_scale_left, inner_scale_right, hd]
    push_cast; rfl
  rw [h.r_pair _ _ he hf ht hs, h.gram _ (unit_scale_ne he ht) (unit_scale_ne hf hs) _ hxy,
    hd, Complex.norm_real, Real.norm_eq_abs, sq_abs, unit_scale_norm he ht, unit_scale_norm hf hs]
  generalize hv : ‖v‖ ^ 2 = a
  have ha : 0 ≤ a := hv ▸ sq_nonneg _
  unfold p q
  field_simp
  ring

private lemma r_pair_lim (v : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {d : ℝ} (hd : ⟪e, f⟫_ℂ = d)
    {α : Type} {l : Filter α} {t s : α → ℝ} (ht : Tendsto t l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun i => pairing (D.r v e (t i)) (D.r v f (s i))) l (𝓝 (2 * ‖v‖ ^ 2 * d)) := by
  let a := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hl := ((((p_lim ha).comp ht).mul ((p_lim ha).comp hs)).mul_const
    (a ^ 2 * (1 + d ^ 2))).add ((((q_lim ha).comp ht).mul ((q_lim ha).comp hs)).mul_const
    (2 * a * d))
  rw [zero_mul, zero_mul, one_mul, one_mul, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hs.eventually (eventually_gt_atTop 0)]
    with i hi hi'
  exact (h.r_pair_same v he hf hd hi hi').symm

variable [CompleteSpace Y]

lemma tendsto (v : M) (he : ‖e‖ = 1) : Tendsto (D.r v e) atTop (𝓝 (D.L v e)) := by
  suffices hc : Cauchy (map (D.r v e) atTop) by
    obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.mp hc
    rw [L, hy.limUnder_eq]
    exact hy
  refine cauchy_map_iff.mpr ⟨inferInstance, ?_⟩
  have hp {t s} := h.r_pair_lim (t := t) (s := s) (α := ℝ × ℝ) (l := atTop ×ˢ atTop) v he he (inner_self _)
  have hx := ((hp tendsto_fst tendsto_fst).add (hp tendsto_snd tendsto_snd)).sub
    ((hp tendsto_fst tendsto_snd).const_mul 2)
  rw [← two_mul, sub_self] at hx
  simp only [pairing_self, ← dist_sq_eq] at hx
  have hy := hx.sqrt
  simp only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] at hy
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_uniformity_dist.mp hs
  exact mem_of_superset (hy (gt_mem_nhds hε)) (fun _ hi => hsub hi)

lemma same (v : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) {d : ℝ} (hd : ⟪e, f⟫_ℂ = d) :
    pairing (D.L v e) (D.L v f) = 2 * ‖v‖ ^ 2 * d :=
  tendsto_nhds_unique ((h.tendsto v he).pairing (h.tendsto v hf))
    (h.r_pair_lim v he hf hd tendsto_id tendsto_id)

lemma norm (v : M) (he : ‖e‖ = 1) : pairing (D.L v e) (D.L v e) = 2 * ‖v‖ ^ 2 := by
  rw [h.same v he he (inner_self _), he, one_pow, mul_one]

lemma approx (v : M) (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    dist (D.L v e) (D.r v e s) ^ 2 = 2 * ‖v‖ ^ 4 / (s ^ 2 + ‖v‖ ^ 2) := by
  let a := ‖v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hd : ⟪e, e⟫_ℂ = ((1:ℝ) : ℂ) := by rw [inner_self, he, one_pow]
  have hl := (((p_lim ha).mul_const (p a s)).mul_const (a ^ 2 * (1 + 1 ^ 2))).add
    (((q_lim ha).mul_const (q a s)).mul_const (2 * a * 1))
  have hx := tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto v he).pairing (tendsto_const_nhds (x := D.r v e s))) hl (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact h.r_pair_same v he he hd ht hs)
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, h.norm v he, hx, h.r_pair_same v he he hd hs hs,
    add_comm (s ^ 2)]
  unfold p q a
  field_simp
  ring

variable [CAT0Cone Y]

private lemma unit_test {v : M} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    {d : ℝ} (hd : ⟪e, f⟫_ℂ = d) (hs : d ^ 2 = 1) :
    pairing (D.L v e) (D.T v f) = d := by
  have hl := (q_lim zero_le_one).mul_const d
  rw [one_mul] at hl
  refine tendsto_nhds_unique_of_eventuallyEq ((h.tendsto v he).pairing tendsto_const_nhds) hl ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have eq : D.T v f = D.shift 1 v f 0 e := by simp [shift]
  have hx := unit_scale_ne he ht
  have hy := unit_ne hf
  have htd : ⟪t • e, f⟫_ℂ = ((t * d : ℝ) : ℂ) := by rw [inner_scale_left, hd, Complex.ofReal_mul]
  rw [eq, r, h.trans.expand ht.le zero_le_one ht.le (le_refl 0) hx hy he he,
    h.gram v hx hy _ htd, h.trans.mixed v hy he, norm_inner_symm f e, hd, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, unit_scale_norm he ht, hv, hf]
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_pow]
  unfold q
  field_simp
  linear_combination -hs

lemma unit_shift {v : M} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    coneAdd (D.L v e) (D.T v (-e)) = D.T v e := by
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  have hd : ⟪e, e⟫_ℂ = ((1:ℝ) : ℂ) := by rw [inner_self, he, one_pow]
  have hd' : ⟪e, -e⟫_ℂ = ((-1:ℝ) : ℂ) := by rw [inner_neg_right, hd, Complex.ofReal_neg]
  have hp := pairing_coneAdd_ge (D.L v e) (D.T v (-e)) (D.T v e)
  rw [h.unit_test hv he he hd (by norm_num), pairing_comm (D.T _ _),
    h.gram v (unit_ne he) (unit_ne he') _ hd', hv, he, he'] at hp
  apply eq_of_gram
  rw [pairing_coneAdd_self, h.norm v he, h.unit_test hv he he' hd' (by norm_num),
    h.gram v (unit_ne he') (unit_ne he') _ (inner_self _), h.gram v (unit_ne he) (unit_ne he) _ hd,
    hv, he, he']
  linarith

lemma opposite (v : M) (he : ‖e‖ = 1) : coneAdd (D.L v e) (D.L v (-e)) = 0 := by
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  have hd : ⟪e, -e⟫_ℂ = ((-1:ℝ) : ℂ) := by rw [inner_neg_right, inner_self, he]; simp
  apply eq_of_gram
  rw [pairing_coneAdd_self, h.norm v he, h.norm v he', h.same v he he' hd, pairing_zero, pairing_zero]
  linarith

lemma split (v : M) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫_ℂ = 0)
    {g} (hg : ‖g‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a ^ 2 + b ^ 2 = 1) (heq : g = a • e + b • f) :
    D.L v g = coneAdd (dilate a (D.L v e)) (dilate b (D.L v f)) := by
  have he' : ⟪e, g⟫_ℂ = a := by
    rw [heq, inner_add_right, inner_scale_right, inner_scale_right, ho, inner_self, he]
    simp
  have hf' : ⟪f, g⟫_ℂ = b := by
    rw [heq, inner_add_right, inner_scale_right, inner_scale_right, inner_eq_zero_symm.mp ho,
      inner_self, hf]
    simp
  have hp := pairing_coneAdd_ge (dilate a (D.L v e)) (dilate b (D.L v f)) (D.L v g)
  rw [pairing_dilate _ _ ha, pairing_dilate _ _ hb, h.same v he hg he', h.same v hf hg hf'] at hp
  symm
  apply eq_of_gram
  rw [pairing_coneAdd_self, pairing_dilate _ _ ha, pairing_dilate_right _ _ ha,
    pairing_dilate _ _ hb, pairing_dilate_right _ _ hb, pairing_dilate _ _ ha,
    pairing_dilate_right _ _ hb, h.same v he hf (d := 0) (by simp [ho]),
    h.norm v he, h.norm v hf, h.norm v hg]
  linear_combination 2 * hp - 2 * ‖v‖ ^ 2 * hs

end Regular
end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
