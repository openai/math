module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Shadow

/-!
# Recession at arbitrary auxiliary vectors
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Canvas

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}


def Canvas.mark (D : Canvas ι M Y) (v : M) (x : Vec ι) : Y :=
  dilate ‖x‖ (D.L v (‖x‖⁻¹ • x))

variable [CAT0Cone Y]

omit [InnerProductSpace ℂ M] [NormedAddCommGroup M] in
lemma Canvas.mark_unit (D : Canvas ι M Y) (v : M) {e : Vec ι} (he : ‖e‖ = 1) :
    D.mark v e = D.L v e := by simp [mark, he]

private lemma normalize_unit {x : Vec ι} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

namespace Resolved

variable (h : Resolved D)
include h

lemma pair (v w : M) (x y : Vec ι) :
    pairing (D.mark v x) (D.mark w y) = 2 * (⟪v, w⟫_ℂ * ⟪y, x⟫_ℂ).re := by
  unfold Canvas.mark
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hr := norm_ne_zero_iff.mpr hx
  have hs := norm_ne_zero_iff.mpr hy
  rw [pairing_dilate _ _ (norm_nonneg _), pairing_dilate_right _ _ (norm_nonneg _),
    h.tensor v w (normalize_unit hx) (normalize_unit hy),
    inner_scale_left, inner_scale_right, mul_left_comm (⟪v, w⟫_ℂ), mul_left_comm (⟪v, w⟫_ℂ)]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

/-- To propagate a scale-stable property of unit markers. -/
lemma cases_mark [CompleteSpace Y] (v : M) (x : Vec ι) :
    D.mark v x = 0 ∨ ∃ (z : M) (e : Vec ι) (a : ℝ),
      ‖z‖ = 1 ∧ ‖e‖ = 1 ∧ 0 ≤ a ∧ D.mark v x = dilate a (D.L z e) := by
  by_cases hv : v = 0
  · left; apply eq_of_gram
    rw [h.pair, hv]; simp
  by_cases hx : x = 0
  · left; simp [mark, hx]
  have hpos := norm_pos_iff.mpr hv
  let z := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne']
  have hv' : ((‖v‖ : ℝ) : ℂ) • z = v := by
    unfold z
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  right
  refine ⟨z, _, ‖x‖ * ‖v‖, hz, normalize_unit hx, by positivity, ?_⟩
  rw [← dilate_dilate _ (norm_nonneg x) (norm_nonneg v),
    ← h.reg.scale h.projective z (normalize_unit hx) hpos, hv']
  rfl

end Resolved

omit [InnerProductSpace ℂ M] [CAT0Cone Y] in
lemma Canvas.Regular.approx_opposite (h : D.Regular) (dim : 4 ≤ Fintype.card ι)
    {v : M} (hv : ‖v‖ = 1) {e : Vec ι} (he : ‖e‖ = 1) :
    pairing (D.T v e) (D.T v (-e)) = 0 ∧
    ∃ y : ℕ → Vec ι, (∀ n, LinearIndependent ℂ ![e, y n] ∧ 1 + ⟪e, y n⟫_ℂ = 0) ∧
      Tendsto (fun n => D.T v (y n)) atTop (𝓝 (D.T v (-e))) := by
  have hx := unit_ne he
  have hx' : -e ≠ 0 := neg_ne_zero.mpr hx
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self, he]; simp
  constructor
  · rw [h.gram v hx hx' (-1) (by rw [inner_neg_right, hee]; simp), hv]
    norm_num
  obtain ⟨f,hf,hf'⟩ := exists_aux (fun _ : Fin 1 => e) (by omega)
  have ho : ⟪e, f⟫_ℂ = 0 := hf' 0
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  let y n := -e + t n • f
  have hy n : ⟪e, y n⟫_ℂ = -1 := by
    unfold y
    rw [inner_add_right, inner_neg_right, hee, inner_scale_right, ho, mul_zero, add_zero]
  have hn n : y n ≠ 0 := by
    intro h0
    have hy' := hy n
    rw [h0, inner_zero_right] at hy'
    norm_num at hy'
  refine ⟨y, fun n => ⟨?_, by rw [hy, add_neg_cancel]⟩, ?_⟩
  · refine linearIndependent_fin2.mpr ⟨hn n, fun a ha => ?_⟩
    change a • y n = e at ha
    have hh : 1 = -a := calc
      1 = ⟪e, a • y n⟫_ℂ := by rw [ha, hee]
      _ = _ := by rw [inner_smul_right, hy, mul_neg_one]
    have han : a = -1 := by rw [hh, neg_neg]
    rw [han, neg_one_smul] at ha
    have hy' : y n = -e := neg_injective (by rw [ha, neg_neg])
    unfold y at hy'
    have ht : t n ≠ 0 := by unfold t; positivity
    exact smul_ne_zero ht (unit_ne hf) (add_left_cancel (hy'.trans (add_zero _).symm))
  · have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hl : Tendsto y atTop (𝓝 (-e)) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := -e)).add (ht.smul (tendsto_const_nhds (x := f)))
    have hn1 {x} (hx : x ≠ 0) : pairing (D.T v x) (D.T v x) = 1 := by
      rw [h.gram v hx hx _ (inner_self _), hv]
      field_simp
    have hp n : pairing (D.T v (-e)) (D.T v (y n)) = 2 / (1 + ‖y n‖ ^ 2) := by
      rw [h.gram v hx' (hn n) 1 (by rw [inner_neg_left, hy]; simp), hv, norm_neg, he]
      rw [← div_div]
      norm_num
    have hdist : Tendsto (fun n => dist (D.T v (y n)) (D.T v (-e)) ^ 2) atTop (𝓝 0) := by
      have hd := (tendsto_const_nhds (x := (1:ℝ)+1)).sub
        (((tendsto_const_nhds (x := (2:ℝ))).div ((hl.norm.pow 2).const_add 1)
          (by positivity)).const_mul 2)
      rw [norm_neg, he, show (1:ℝ)+1 - 2 * (2 / (1 + 1 ^ 2)) = 0 by norm_num] at hd
      refine hd.congr' (Eventually.of_forall fun n => ?_)
      simp only [Pi.div_apply]
      rw [dist_comm, dist_sq_eq, ← pairing_self, ← pairing_self, hn1 hx', hn1 (hn n), hp]
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hdist.sqrt

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
