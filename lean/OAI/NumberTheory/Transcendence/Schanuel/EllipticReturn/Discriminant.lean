module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Matrix.Normed

/-!
# Discriminant estimates for elliptic returns

The modular discriminant multiplied by (τ + i)¹² gives a nonvanishing
holomorphic function for the return estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
namespace Travel

open UpperHalfPlane MatrixGroups Set Filter Metric Real
open scoped Topology

local notation "SL" => SL(2, ℤ)

/-- Sup of absolute values of entries. -/
def size (g : SL) : ℝ := ‖fun i j => g i j‖

lemma entry_le (g : SL) (i j : Fin 2) : ‖g i j‖ ≤ size g :=
  Matrix.norm_entry_le_entrywise_sup_norm g.val

lemma size_le {g : SL} {r : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) : size g ≤ r :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i => (pi_norm_le_iff_of_nonempty _).mpr (h i)

lemma one_le_size (g : SL) : 1 ≤ size g := by
  obtain ⟨i, j, h⟩ : ∃ i j, g i j ≠ 0 := by
    by_contra! h
    have h0 : g.val = 0 := Matrix.ext h
    have h1 := g.property
    simp [h0] at h1
  apply le_trans _ (entry_le g i j)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs h

lemma size_pos (g : SL) : 0 < size g := one_pos.trans_le (one_le_size g)

lemma size_mul (g h : SL) : size (g * h) ≤ 2 * (size g * size h) := by
  apply size_le
  intro i j
  change ‖∑ k, g i k * h k j‖ ≤ _
  calc
    _ ≤ ∑ _k : Fin 2, size g * size h := norm_sum_le_of_le _ fun k _ =>
      norm_mul_le_of_le (entry_le g i k) (entry_le h k j)
    _ = _ := by simp

/-- Generous strip containing both the fundamental domain and thickened Kites. -/
def strip : Set ℍ := {τ | |τ.re| ≤ 5 ∧ 1/2 ≤ τ.im}

lemma compact_strip (R : ℝ) : IsCompact (strip ∩ {τ | τ.im ≤ R}) := by
  rw [isEmbedding_coe.isCompact_iff]
  convert (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).reProdIm
    (isCompact_Icc (a := (1/2 : ℝ)) (b := R)) using 1
  ext z
  rw [Complex.mem_reProdIm, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨τ, ⟨⟨h1,h2⟩,h3⟩, rfl⟩
    exact ⟨h1,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨z, lt_of_lt_of_le (by norm_num) h2⟩, ⟨⟨h1,h2⟩,h3⟩, rfl⟩

private lemma row_bound {τ : ℍ} (hτ : τ ∈ strip) (a b : ℤ) {r : ℝ}
    (hr : ‖a * (τ : ℂ) + b‖ ≤ r) :
    ‖a‖ ≤ 11*r ∧ ‖b‖ ≤ 11*r := by
  have rn : 0 ≤ r := (norm_nonneg _).trans hr
  have him := (Complex.abs_im_le_norm _).trans hr
  have hre := (Complex.abs_re_le_norm _).trans hr
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, coe_re, coe_im] at him hre
  rw [abs_mul, abs_of_pos τ.im_pos] at him
  rw [Int.norm_eq_abs, Int.norm_eq_abs]
  have ha : |(a : ℝ)| ≤ 2*r := by
    linarith only [him, mul_le_mul_of_nonneg_left hτ.2 (abs_nonneg (a : ℝ))]
  refine ⟨ha.trans (by linarith only [rn]), ?_⟩
  have hb : |a * τ.re| ≤ 2*r * 5 := by
    rw [abs_mul]
    exact mul_le_mul ha hτ.1 (abs_nonneg _) (by positivity)
  rw [abs_le] at hb hre ⊢
  constructor <;> linarith only [hb,hre]

lemma one_le_add_I_norm (τ : ℍ) : 1 ≤ ‖(τ : ℂ) + Complex.I‖ := by
  apply le_trans _ (Complex.im_le_norm _)
  rw [Complex.add_im, Complex.I_im, coe_im]
  exact le_add_of_nonneg_left τ.im_pos.le

lemma add_I_ne (τ : ℍ) : (τ : ℂ) + Complex.I ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (one_le_add_I_norm τ))

private lemma denom_size (g : SL) {τ : ℍ} (hτ : τ ∈ strip) :
    size g ≤ 22 * (‖denom g τ‖ * ‖↑(g • τ) + Complex.I‖) := by
  have hg : ((g • τ : ℍ) : ℂ) = num g τ / denom g τ :=
    coe_smul_of_det_pos (by simp) _
  let D := ‖denom g τ‖
  let R := ‖↑(g • τ : ℍ) + Complex.I‖
  have R1 : 1 ≤ R := one_le_add_I_norm _
  have dh : ‖denom g τ‖ ≤ 2 * (D * R) := by
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith only [R1])

  have nh : ‖num g τ‖ ≤ 2 * (D * R) := by
    rw [← (eq_div_iff (denom_ne_zero _ τ)).mp hg, norm_mul, mul_comm, mul_left_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← add_sub_cancel_right ((g • τ : ℍ) : ℂ) Complex.I]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I, two_mul]
    exact add_le_add le_rfl R1
  have d := row_bound hτ (g 1 0) (g 1 1) (r := 2 * (D * R)) (by simpa [denom] using dh)
  have n := row_bound hτ (g 0 0) (g 0 1) (r := 2 * (D * R)) (by simpa [num] using nh)
  rw [show (22:ℝ) = 11 * 2 by norm_num, mul_assoc]
  apply size_le
  intro i j
  fin_cases i <;> fin_cases j
  · exact n.1
  · exact n.2
  · exact d.1
  · exact d.2

private lemma delta_smul (g : SL) (τ : ℍ) :
    ModularForm.discriminant (g • τ) = denom g τ ^ 12 * ModularForm.discriminant τ := by
  have h := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant
    (Γ := 𝒮ℒ) (γ := (g : GL (Fin 2) ℝ)) ⟨g, rfl⟩ τ
  rw [zpow_ofNat] at h
  exact h

local notation "Δ" => ModularForm.discriminant

lemma delta_hol : AnalyticOnNhd ℂ (Δ ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').analyticOnNhd isOpen_upperHalfPlaneSet

lemma delta_cont : Continuous Δ :=
  CuspForm.discriminant.holo'.continuous

lemma delta_pos (τ : ℍ) : 0 < ‖Δ τ‖ := norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)

private lemma delta_cost :
    ∃ C : ℝ, ∀ τ ∈ strip, -2 * π * τ.im ≤ C + log ‖Δ τ‖ := by
  obtain ⟨c, hc, h⟩ := ModularForm.exp_isBigO_discriminant.exists_pos
  obtain ⟨R, hR⟩ := (atImInfty_mem _).mp h.bound
  have cont : Continuous fun τ : ℍ => -2 * π * τ.im - log ‖Δ τ‖ :=
    (continuous_const.mul continuous_im).sub (delta_cont.norm.log fun τ => (delta_pos τ).ne')
  obtain ⟨B, hB⟩ := (compact_strip R).bddAbove_image cont.continuousOn
  refine ⟨max (log c) B, fun τ hτ => ?_⟩
  rcases le_total R τ.im with hrt | htr
  · have h : ‖exp (-2 * π * τ.im)‖ ≤ c * ‖Δ τ‖ := hR τ hrt
    rw [Real.norm_of_nonneg (exp_pos _).le] at h
    have l := log_le_log (exp_pos _) h
    rw [log_exp, log_mul hc.ne' (delta_pos τ).ne'] at l
    exact l.trans (add_le_add (le_max_left _ _) le_rfl)
  · apply sub_le_iff_le_add.mp
    exact le_max_of_le_right (hB (mem_image_of_mem _ ⟨hτ, htr⟩))

/-- The Delta factor in the return potential. -/
def scaledDelta (τ : ℍ) : ℂ := Δ τ * ((τ : ℂ) + Complex.I)^12

lemma scaledDelta_ne_zero (τ : ℍ) : scaledDelta τ ≠ 0 :=
  mul_ne_zero (ModularForm.discriminant_ne_zero τ) (pow_ne_zero _ (add_I_ne _))

lemma continuous_scaledDelta : Continuous scaledDelta :=
  delta_cont.mul ((continuous_coe.add continuous_const).pow 12)

lemma analytic_scaledDelta : AnalyticOnNhd ℂ (scaledDelta ∘ ofComplex) upperHalfPlaneSet := by
  refine (delta_hol.mul ((analyticOnNhd_id.add (analyticOnNhd_const (v := Complex.I))).pow 12)).congr
    isOpen_upperHalfPlaneSet ?_
  intro z hz
  simp [Function.comp, scaledDelta, ofComplex_apply_of_im_pos hz]

/-- The scaled discriminant bounds the logarithmic size of a deck transformation in terms of cusp height. -/
lemma scaledDelta_bound :
    ∃ C : ℝ, ∀ (g : SL) (τ), τ ∈ strip →
      log (size g) ≤ log ‖scaledDelta (g • τ)‖ + 2*π * τ.im + C := by
  obtain ⟨C, hC⟩ := delta_cost
  refine ⟨C + 12 * log 22, fun g τ hτ => ?_⟩
  have cost := hC τ hτ
  have hd := log_le_log (size_pos g) (denom_size g hτ)
  have hd0 : ‖denom g τ‖ ≠ 0 := norm_ne_zero_iff.mpr (denom_ne_zero _ _)
  have ht0 := norm_ne_zero_iff.mpr (add_I_ne (g • τ))
  rw [log_mul (by norm_num) (mul_ne_zero hd0 ht0), log_mul hd0 ht0] at hd

  rw [scaledDelta, delta_smul, norm_mul, norm_mul, norm_pow, norm_pow,
      log_mul (mul_ne_zero (pow_ne_zero _ hd0) (delta_pos _).ne') (pow_ne_zero _ ht0),
      log_mul (pow_ne_zero _ hd0) (delta_pos _).ne', log_pow, log_pow, Nat.cast_ofNat]
  linarith only [log_nonneg (one_le_size g), hd, cost]

def inner : Set ℍ := {v | |v.re| < 5 ∧ 1/2 < v.im}

lemma inner_sub : inner ⊆ strip := fun _ h => ⟨h.1.le, h.2.le⟩

lemma isOpen_inner : IsOpen inner :=
  (isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const continuous_im)

lemma reduce (τ : ℍ) : ∃ (g : SL), ∃ v ∈ inner, τ = g • v := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨g⁻¹,g • τ,⟨lt_of_le_of_lt hg.2 (by norm_num),?_⟩,(inv_smul_smul g τ).symm⟩
  by_contra! h
  have := pow_le_pow_left₀ (im_pos _).le h 2
  linarith only [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg,this]

lemma cont_act (g : SL) : Continuous (fun τ : ℍ => g • τ) :=
  continuous_const_smul (g : GL (Fin 2) ℝ)

lemma cosets (Γ : Subgroup SL) [Γ.FiniteIndex] :
    ∃ s : Set SL, s.Finite ∧ ∀ g : SL, ∃ d ∈ s, g * d ∈ Γ := by
  refine ⟨range (fun q : SL ⧸ Γ => q.out),finite_range _,fun g => ?_⟩
  let q : SL ⧸ Γ := (g⁻¹ : SL)
  refine ⟨q.out,mem_range_self q,?_⟩
  rw [← inv_inv g]
  exact QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm

end Travel
end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
