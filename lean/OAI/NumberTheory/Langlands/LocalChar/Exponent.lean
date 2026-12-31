module

public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Module character and real exponent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

namespace LocalChar

open Langlands

theorem modulus_pos (x : Kˣ) : 0 < (modulus K x : ℝ) := by
  rw [coe_modulus]
  exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

/-- The character x ↦ |x|^s (normalized absolute value). -/
def normPow (s : ℂ) : LocalChar K where
  toFun x := Units.mk0 (Complex.exp (s * Real.log (modulus K x))) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by
    simp [Real.log_mul (modulus_pos K x).ne' (modulus_pos K y).ne', mul_add, Complex.exp_add])
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    show Continuous (fun x : Kˣ ↦ Complex.exp (s * Real.log (modulus K x))) from
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((NNReal.continuous_coe.comp ((continuous_modulus K).comp Units.continuous_val)).log
        (fun x ↦ (modulus_pos K x).ne'))))

variable {K}

theorem coe_normPow (s : ℂ) (x : Kˣ) :
    (normPow K s x : ℂ) = Complex.exp (s * Real.log (modulus K x)) := rfl

theorem norm_normPow (s : ℂ) (x : Kˣ) :
    ‖(normPow K s x : ℂ)‖ = (modulus K x : ℝ) ^ s.re := by
  simp [coe_normPow, Real.rpow_def_of_pos (modulus_pos K x), Complex.norm_exp, mul_comm]

variable (K)

@[simp] theorem normPow_zero : normPow K 0 = 1 :=
  ContinuousMonoidHom.ext (fun x ↦ Units.ext (by simp [coe_normPow]))

theorem normPow_add (s t : ℂ) : normPow K (s+t) = normPow K s * normPow K t :=
  ContinuousMonoidHom.ext (fun x ↦ Units.ext (by simp [coe_normPow, add_mul, Complex.exp_add]))

@[simp] theorem normPow_neg (s : ℂ) : normPow K (-s) = (normPow K s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← normPow_add, neg_add_cancel, normPow_zero])

theorem exists_modulus_gt_one : ∃ x : Kˣ, 1 < (modulus K x : ℝ) := by
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  refine ⟨Units.mk0 x (norm_pos_iff.mp (one_pos.trans hx)), ?_⟩
  rw [coe_modulus]
  exact one_lt_pow₀ hx (absDegree_pos K).ne'

variable {K}

/-- A character with unitary value at one point of norm > 1 is unitary. -/
theorem isUnitary_of_one_lt {χ : LocalChar K} (x : Kˣ) (hx : 1 < ‖(x : K)‖)
    (h : ‖(χ x : ℂ)‖ = 1) : χ.IsUnitary := by
  let S : Set Kˣ := {y | ‖(y : K)‖ ∈ Set.Icc 1 ‖(x : K)‖}
  have himage :
      Units.val '' S = Metric.closedBall 0 ‖(x : K)‖ ∩ {y : K | 1 ≤ ‖y‖} := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred]
    constructor
    · rintro ⟨_, ⟨hy, hy'⟩, rfl⟩; exact ⟨hy', hy⟩
    · rintro ⟨hy', hy⟩
      exact ⟨Units.mk0 y (norm_pos_iff.mp (zero_lt_one.trans_le hy)), ⟨hy, hy'⟩, rfl⟩
  have hc : IsCompact S := by
    rw [Units.isEmbedding_val₀.isCompact_iff, himage]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨M, hM⟩ := hc.bddAbove_image (Units.continuous_val.comp χ.continuous).norm.continuousOn
  have bound (y : Kˣ) : ‖(χ y : ℂ)‖ ≤ M := by
    obtain ⟨n, hyn, hyn'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) hx
    have hxn : 0 < ‖(x : K)‖ ^ n := zpow_pos (one_pos.trans hx) _

    have hy : y / x ^ n ∈ S := by
      change ‖((y / x ^ n : Kˣ) : K)‖ ∈ Set.Icc _ _
      rw [Units.val_div_eq_div_val, norm_div, Units.val_zpow_eq_zpow_val, norm_zpow]
      refine ⟨(one_le_div hxn).mpr hyn, (div_le_iff₀ hxn).mpr ?_⟩
      simpa [zpow_add₀ (norm_ne_zero_iff.mpr x.ne_zero), mul_comm] using hyn'.le
    have : ‖(χ (y / x ^ n) : ℂ)‖ ≤ M := hM (Set.mem_image_of_mem _ hy)
    simpa [h] using this
  have upper (y : Kˣ) : ‖(χ y : ℂ)‖ ≤ 1 := by
    by_contra! hy
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hy
    exact hn.not_ge (by simpa using bound (y ^ n))
  intro y
  refine le_antisymm (upper y) ?_
  have hi := upper y⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
  exact (inv_le_one₀ (norm_pos_iff.mpr (χ y).ne_zero)).mp hi

private theorem exists_unitary_div (χ : LocalChar K) :
    ∃ s : ℝ, (χ / normPow K s).IsUnitary := by
  obtain ⟨x, hx⟩ := exists_modulus_gt_one K
  have hx' : 1 < ‖(x : K)‖ := by
    contrapose! hx
    rw [coe_modulus]
    exact pow_le_one₀ (norm_nonneg _) hx
  refine ⟨Real.log ‖(χ x : ℂ)‖ / Real.log (modulus K x), isUnitary_of_one_lt x hx' ?_⟩
  change ‖(↑(χ x / normPow K _ x) : ℂ)‖ = 1
  rw [Units.val_div_eq_div_val, norm_div, norm_normPow, Complex.ofReal_re,
    Real.rpow_def_of_pos (one_pos.trans hx), mul_div_cancel₀ _ (Real.log_pos hx).ne',
    Real.exp_log (norm_pos_iff.mpr (χ x).ne_zero),
    div_self (norm_ne_zero_iff.mpr (χ x).ne_zero)]

/-- Real exponent of a character. -/
@[no_expose] def exponent (χ : LocalChar K) : ℝ := (exists_unitary_div χ).choose

def unitaryPart (χ : LocalChar K) : LocalChar K := χ / normPow K χ.exponent

theorem unitaryPart_isUnitary (χ : LocalChar K) : χ.unitaryPart.IsUnitary :=
  (exists_unitary_div χ).choose_spec

theorem norm_apply (χ : LocalChar K) (x : Kˣ) :
    ‖(χ x : ℂ)‖ = (modulus K x : ℝ) ^ χ.exponent := by
  have h : ‖(↑(χ x / normPow K χ.exponent x) : ℂ)‖ = 1 := χ.unitaryPart_isUnitary x
  rw [Units.val_div_eq_div_val, norm_div, div_eq_one_iff_eq
    (norm_ne_zero_iff.mpr (Units.ne_zero _)), norm_normPow, Complex.ofReal_re] at h
  exact h

theorem exponent_eq {χ : LocalChar K} {s : ℝ}
    (h : ∀ x : Kˣ, ‖(χ x : ℂ)‖ = (modulus K x : ℝ) ^ s) :
    χ.exponent = s := by
  obtain ⟨x, hx⟩ := exists_modulus_gt_one K
  exact (Real.strictMono_rpow_of_base_gt_one hx).injective ((χ.norm_apply x).symm.trans (h x))

theorem isUnitary_iff (χ : LocalChar K) : χ.IsUnitary ↔ χ.exponent = 0 :=
  ⟨fun h ↦ exponent_eq (fun x ↦ by simpa using h x), fun h x ↦ by rw [norm_apply, h, Real.rpow_zero]⟩

@[simp] theorem exponent_one : exponent (K := K) 1 = 0 :=
  exponent_eq (fun x ↦ by simp)

@[simp] theorem exponent_mul (χ η : LocalChar K) :
    exponent (χ * η) = χ.exponent + η.exponent :=
  exponent_eq (fun x ↦ by simp [norm_apply, Real.rpow_add (modulus_pos K x)])

@[simp] theorem exponent_inv (χ : LocalChar K) : exponent χ⁻¹ = -χ.exponent := by
  apply eq_neg_of_add_eq_zero_right
  rw [← exponent_mul, mul_inv_cancel, exponent_one]

@[simp] theorem exponent_div (χ η : LocalChar K) :
    exponent (χ / η) = χ.exponent - η.exponent := by
  simp [div_eq_mul_inv, sub_eq_add_neg]

@[simp] theorem exponent_normPow (s : ℂ) :
    (normPow K s).exponent = s.re := exponent_eq (norm_normPow s)

end LocalChar

end OAI.NumberTheory.Langlands
