module

public import OAI.NumberTheory.Langlands.LocalChar.ArchBase
import OAI.GroupTheory.Langlands.RealCharacter

/-!
# Classification of archimedean characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open GroupTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Positive ray, parametrized to have modulus exp(t). -/
def radial (t : ℝ) : Kˣ :=
  Units.mk0 (realHom K (Real.exp (t / absDegree K)))
    ((map_ne_zero _).mpr (Real.exp_ne_zero _))

theorem radial_zero : radial K 0 = 1 := by ext; simp [radial]

theorem radial_add (x y : ℝ) : radial K (x + y) = radial K x * radial K y := by
  ext
  simp [radial, add_div, Real.exp_add]

theorem continuous_radial : Continuous (radial K) :=
  Units.isEmbedding_val₀.continuous_iff.mpr ((isometry_realHom K).continuous.comp
    (Real.continuous_exp.comp (continuous_id'.div_const _)))

theorem norm_radial (t : ℝ) :
    ‖(radial K t : K)‖ = Real.exp (t / absDegree K) := by
  rw [← norm_archEmb]
  simp [radial, -Complex.ofReal_exp]

theorem modulus_radial (t : ℝ) :
    (modulus K (radial K t) : ℝ) = Real.exp t := by
  have h : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
  rw [coe_modulus, norm_radial, ← Real.exp_nat_mul, mul_div_cancel₀ _ h]

theorem arch_radial (m : ℤ) (s : ℂ) (t : ℝ) :
    (arch K m s (radial K t) : ℂ) = Complex.exp (s * t) := by
  rw [coe_arch, norm_radial, modulus_radial, Real.log_exp]
  simp [radial]

variable {K}

theorem arch_ext {χ η : LocalChar K}
    (h : ∀ t : ℝ, (χ (radial K t) : ℂ) = η (radial K t))
    (h' : ∀ x : Kˣ, ‖(x : K)‖ = 1 → (χ x : ℂ) = η x) : χ = η := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  let t := Real.log ‖(x : K)‖ * absDegree K
  have hx : ‖((x / radial K t : Kˣ) : K)‖ = 1 := by
    have hd : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
    rw [Units.val_div_eq_div_val, norm_div, norm_radial, show t / absDegree K = _ from
      mul_div_cancel_right₀ _ hd, Real.exp_log (norm_pos_iff.mpr x.ne_zero),
      div_self (norm_ne_zero_iff.mpr x.ne_zero)]
  rw [← div_mul_cancel x (radial K t), map_mul, map_mul, Units.ext (h t), Units.ext (h' _ hx)]

private theorem eq_sign (d : absDegree K = 1) (x : Kˣ) (h : ‖(x : K)‖ = 1) :
    x = 1 ∨ x = -1 := by
  obtain ⟨r, hr⟩ := surjective_realHom d x
  rw [← hr, ← norm_archEmb, archEmb_realHom, Complex.norm_real, Real.norm_eq_abs, abs_eq
    zero_le_one] at h
  rcases h with rfl|rfl <;> simp [Units.ext_iff, ← hr]

section DegreeTwo
variable (d : absDegree K = 2)
open Complex

private def angle (t : ℝ) : Kˣ :=
  Units.mk0 ((archEmbEquiv d).symm (exp (I*t))) ((map_ne_zero _).mpr (exp_ne_zero _))

private theorem emb_angle (t : ℝ) : archEmb K (angle d t) = exp (I*t) :=
  (archEmbEquiv d).apply_symm_apply _

private theorem arch_angle (m : ℤ) (s : ℂ) (t : ℝ) :
    (arch K m s (angle d t) : ℂ) = exp ((m*I)*t) := by
  have hn : ‖(angle d t : K)‖ = 1 := by
    rw [← norm_archEmb, emb_angle]; simp [norm_exp]
  rw [coe_arch, emb_angle, coe_modulus, hn, mul_assoc, exp_int_mul]
  simp

include d in
private theorem exists_angle (x : Kˣ) (hx : ‖(x : K)‖ = 1) :
    ∃ t, angle d t = x := by
  refine ⟨(archEmb K x).arg, Units.ext ((archEmb K).injective ?_)⟩
  rw [emb_angle, mul_comm]
  simpa [hx] using Complex.norm_mul_exp_arg_mul_I (archEmb K x)

private theorem angle_character (χ : LocalChar K) :
    ∃ m : ℤ, ∀ t : ℝ, (χ (angle d t) : ℂ) = exp ((m*I)*t) := by
  have hc : Continuous (angle d) :=
    Units.isEmbedding_val₀.continuous_iff.mpr ((isometry_archEmbEquiv_symm d).continuous.comp
      (continuous_exp.comp (continuous_const.mul continuous_ofReal)))
  have h0 : angle d 0 = 1 := Units.ext (by simp [angle])
  have ha x y : angle d (x+y) = angle d x * angle d y := Units.ext (by
    simp [angle, mul_add, exp_add])
  obtain ⟨s, hs⟩ := real_character (fun t ↦ χ (angle d t))
    (Units.continuous_val.comp (χ.continuous.comp hc))
    (by simp [h0]) (by intros; simp [ha])
  have ht : angle d (2 * Real.pi) = 1 := Units.ext (by simp [angle, mul_comm I])
  have h := (hs (2 * Real.pi)).symm
  rw [ht, map_one, Units.val_one, ofReal_mul, ofReal_ofNat, exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have se : s = m * I := by
    apply mul_right_cancel₀ (show (2 * Real.pi : ℂ) ≠ 0 from
      mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [hm]
    ring
  exact ⟨m, se ▸ hs⟩

end DegreeTwo

theorem exists_arch (χ : LocalChar K) :
    ∃ m : ℤ, ∃ s : ℂ, (absDegree K = 1 → m = 0 ∨ m = 1) ∧ arch K m s = χ := by
  obtain ⟨s, hs⟩ := real_character (fun t ↦ χ (radial K t))
    (Units.continuous_val.comp (χ.continuous.comp (continuous_radial K)))
    (by simp [radial_zero]) (by intros; simp [radial_add])
  have hr (m : ℤ) t : (arch K m s (radial K t) : ℂ) = χ (radial K t) :=
    (arch_radial _ _ _ _).trans (hs t).symm
  rcases absDegree_arch K with d|d
  · have hsign : (χ (-1) : ℂ)^2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      simp
    obtain ⟨m, hm, h⟩ : ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ (χ (-1) : ℂ) = (-1 : ℂ)^m := by
      rcases sq_eq_one_iff.mp hsign with h|h
      · exact ⟨0, .inl rfl, by simp [h]⟩
      · exact ⟨1, .inr rfl, by simp [h]⟩
    refine ⟨m, s, fun _ ↦ hm, arch_ext (hr m) ?_⟩
    intro x hx
    rcases eq_sign d x hx with rfl|rfl
    · simp
    · rw [h, arch_neg_one]
  · obtain ⟨m, h⟩ := angle_character d χ
    refine ⟨m, s, by omega, arch_ext (hr m) ?_⟩
    intro x hx
    obtain ⟨t, rfl⟩ := exists_angle d x hx
    rw [h, arch_angle]

/-- Phase weight (normalized to 0 or 1 in the real case). -/
@[no_expose] def weight (χ : LocalChar K) : ℤ := (exists_arch χ).choose

/-- Complex exponent, normalized using modulus (square of norm in the complex case). -/
@[no_expose] def param (χ : LocalChar K) : ℂ := (exists_arch χ).choose_spec.choose

theorem arch_weight_param (χ : LocalChar K) : arch K χ.weight χ.param = χ :=
  (exists_arch χ).choose_spec.choose_spec.2

theorem weight_of_real (χ : LocalChar K) (d : absDegree K = 1) :
    χ.weight = 0 ∨ χ.weight = 1 :=
  (exists_arch χ).choose_spec.choose_spec.1 d

theorem param_radial (χ : LocalChar K) (t : ℝ) :
    (χ (radial K t) : ℂ) = Complex.exp (χ.param * t) := by
  simpa only [arch_weight_param] using arch_radial K χ.weight χ.param t

@[simp] theorem re_param (χ : LocalChar K) : χ.param.re = χ.exponent := by
  simpa only [arch_weight_param] using (exponent_arch (K := K) χ.weight χ.param).symm

theorem weight_neg_one (χ : LocalChar K) :
    (χ (-1) : ℂ) = (-1 : ℂ) ^ χ.weight := by
  simpa only [arch_weight_param] using arch_neg_one (K := K) χ.weight χ.param

@[simp] theorem param_arch (m : ℤ) (s : ℂ) : (arch K m s).param = s :=
  real_character_inj (fun _ ↦ by rw [← param_radial, arch_radial])

theorem weight_arch (m : ℤ) (s : ℂ) :
    (arch K m s).weight = if absDegree K = 1 then m % 2 else m := by
  rcases absDegree_arch K with d|d
  · rw [ite_eq_left d]
    have h := weight_neg_one (arch K m s)
    have pow : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := calc
      _ = (-1 : ℂ) ^ (m % 2 + 2 * (m / 2)) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [arch_neg_one, pow] at h
    rcases weight_of_real (arch K m s) d with h'|h' <;>
      rcases Int.emod_two_eq_zero_or_one m with e|e <;>
      rw [h', e] at h ⊢ <;> norm_num at h
  · rw [ite_eq_right (by omega)]
    suffices hh : ((arch K m s).weight : ℂ) = m by exact_mod_cast hh
    apply mul_right_cancel₀ Complex.I_ne_zero
    refine real_character_inj (fun t ↦ ?_)
    rw [← arch_angle d _ (arch K m s).param, arch_weight_param, arch_angle]

theorem weight_arch_of (m : ℤ) (s : ℂ) (h : absDegree K = 1 → m = 0 ∨ m = 1) :
    (arch K m s).weight = m := by rw [weight_arch]; split <;> omega

theorem arch_ext_iff (χ η : LocalChar K) :
    χ = η ↔ χ.weight = η.weight ∧ χ.param = η.param :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, h'⟩ ↦
    calc χ = _ := (arch_weight_param χ).symm
         _ = _ := by rw [h, h', arch_weight_param]⟩

@[simp] theorem weight_normPow (s : ℂ) : (normPow K s).weight = 0 := by
  rw [← arch_zero, weight_arch_of _ _ (by simp)]

@[simp] theorem param_normPow (s : ℂ) : (normPow K s).param = s := by
  rw [← arch_zero, param_arch]

@[simp] theorem weight_one : weight (K := K) 1 = 0 := by rw [← normPow_zero, weight_normPow]
@[simp] theorem param_one : param (K := K) 1 = 0 := by rw [← normPow_zero, param_normPow]

theorem weight_mul (χ η : LocalChar K) :
    (χ * η).weight = if absDegree K = 1 then (χ.weight + η.weight) % 2 else
      χ.weight + η.weight := by
  simpa only [arch_add, arch_weight_param] using
    weight_arch (K := K) (χ.weight + η.weight) (χ.param + η.param)

@[simp] theorem param_mul (χ η : LocalChar K) : (χ * η).param = χ.param + η.param := by
  simpa only [arch_add, arch_weight_param] using
    param_arch (K := K) (χ.weight + η.weight) (χ.param + η.param)

@[simp] theorem weight_mul_normPow (χ : LocalChar K) (s : ℂ) :
    (χ * normPow K s).weight = χ.weight := by
  rw [weight_mul, weight_normPow, add_zero]
  have := weight_of_real χ
  split <;> omega

theorem weight_inv (χ : LocalChar K) :
    χ⁻¹.weight = if absDegree K = 1 then χ.weight else -χ.weight := by
  have h := weight_arch (K := K) (-χ.weight) (-χ.param)
  rw [arch_neg, arch_weight_param] at h
  rw [h]
  have := weight_of_real χ
  split <;> omega

@[simp] theorem natAbs_weight_inv (χ : LocalChar K) :
    χ⁻¹.weight.natAbs = χ.weight.natAbs := by rw [weight_inv]; split <;> simp

@[simp] theorem param_inv (χ : LocalChar K) : χ⁻¹.param = -χ.param := by
  simpa only [arch_neg, arch_weight_param] using
    param_arch (K := K) (-χ.weight) (-χ.param)

end OAI.NumberTheory.Langlands.LocalChar
