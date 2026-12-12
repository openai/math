module

public import OAI.NumberTheory.Transcendence.Exponential.Numerical.Examples
public import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Fields.Disjoint
import OAI.NumberTheory.Transcendence.Fields.Pair
import OAI.NumberTheory.Transcendence.Shared.TatePi

/-! Exponentiating again. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex IntermediateField

theorem trans_exp {z : ℂ} (hz : z ∉ logField) :
    Transcendental ℚ (exp z) :=
  fun ha => hz (mem_logField (mem_algebraicClosure_iff.mpr ha))

theorem outside_mul {K : Type*} [Field K] [Algebra K ℂ] {F : IntermediateField K ℂ}
    {x y : ℂ} (hx : x ∈ F) (hne : x ≠ 0) (hy : y ∉ F) : x * y ∉ F := by
  intro h
  exact hy (by simpa [hne] using F.div_mem h hx)

theorem trans_pow {z : ℂ} (hz : z ∉ logField) (a : qbar) (ha : a ≠ 1)
    (ℓ : ℂ) (he : exp ℓ = a) :
    Transcendental ℚ (exp (ℓ * z)) := by
  have hn : ℓ ≠ 0 := by
    rintro rfl; rw [exp_zero] at he; exact ha (Subtype.ext he.symm)
  have hm : ℓ ∈ logField := mem_logField (he.symm ▸ a.prop)
  exact trans_exp (outside_mul hm hn hz)


open Polynomial in
theorem exponentiateBranch : ExponentiateBranch := by
  intro E h Y hY P hP z hz
  have hm : z ∉ logField := by
    intro hm
    let b : E := ⟨z, h hm⟩
    let e := RatFunc.algEquivOfTranscendental Y hY
    have he : e.toRingHom (RatFunc.C b) = algebraMap E (↥(adjoin E {Y})) b := by
      rw [← RatFunc.algebraMap_eq_C]
      exact e.commutes b
    have he' : algebraMap (↥(adjoin E {Y})) ℂ (e.toRingHom (RatFunc.C b)) = z := by
      rw [he]
      rfl
    rw [← he', aeval_algebraMap_apply, coe_aeval_eq_eval, eval_map_apply] at hz
    rw [map_eq_zero, map_eq_zero] at hz
    exact hP b hz
  exact ⟨trans_exp hm, trans_pow hm⟩

theorem ExpOverLog.e (h : ExpOverLog) : Transcendental logField (exp 1) :=
  h 1 one_ne_zero


theorem ExpOverLog.e_outside (h : ExpOverLog) : exp 1 ∉ logField :=
  fun hm => h.e (isAlgebraic_algebraMap (A := ℂ) (⟨_, hm⟩ : logField))

theorem PowRatFunc.assemblyStep : ExpOverLog → PowRatFunc := by
  intro h R hR
  apply trans_pow
  let e := RatFunc.algEquivOfTranscendental (exp 1) (h.e.of_tower_top qbar)
  have he : (e R : ℂ) = RatFunc.eval (algebraMap qbar ℂ) (exp 1) R :=
    RatFunc.algEquivOfTranscendental_apply ..
  rw [← he]
  intro hm
  have hi : AlgebraicIndependent logField (fun _ : Unit => exp 1) :=
    algebraicIndependent_unique_type_iff.mpr h.e
  have hd := (AlgebraicDisjoint.of_ai_adjoin hi).linearDisjoint.inf_eq_bot
  rw [Set.range_const] at hd
  have hb : (e R : ℂ) ∈ (⊥ : IntermediateField qbar ℂ) :=
    hd ▸ ⟨(e R).prop, hm⟩
  obtain ⟨b, hb⟩ := mem_bot.mp hb
  apply hR b
  apply e.injective
  rw [← RatFunc.algebraMap_eq_C, e.commutes]
  exact Subtype.ext hb.symm


open Polynomial in
theorem ExpOverLog.outside_quadratic (h : ExpOverLog) (m n : ℤ) (hne : m ≠ 0 ∨ n ≠ 0) :
    m * exp 1 + n * (exp 1)^2 ∉ logField := by
  intro hm
  let a : logField := ⟨_, hm⟩
  apply h.e
  refine ⟨C (m : logField) * X + C (n : logField) * X^2 - C a, ?_, ?_⟩
  · intro he
    have hc (i) := congrArg (fun p : Polynomial logField => p.coeff i) he
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow] at hc
    rcases hne with hne|hne <;> apply hne
    · simpa using hc 1
    · simpa using hc 2
  · simp [a]

theorem trans_real {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x :=
  fun ha => h (ha.algebraMap (A := ℂ))

theorem SchneiderGeneral.assemblyStep : ExpOverLog → SchneiderGeneral := by
  intro h m n hne
  apply trans_real
  push_cast
  exact trans_exp (h.outside_quadratic m n hne)

theorem SchneiderSecond.assemblyStep : SchneiderGeneral → SchneiderSecond := by
  intro h
  rw [SchneiderSecond, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_mul]
  simpa using h 0 1 (by decide)


theorem qbar_of_add_mul {x y : ℂ} (ha : x+y ∈ qbar) (hm : x*y ∈ qbar) :
    x ∈ qbar :=
  isAlgebraic_iff_mem.mp (isAlgebraic_of_add_mul ha hm)

theorem trans_cos {x : ℂ} (h : Transcendental ℚ (exp (I*x))) :
    Transcendental ℚ (cos x) := by
  intro ha
  have hc : cos x ∈ qbar := mem_algebraicClosure_iff.mpr ha
  apply h
  apply mem_algebraicClosure_iff.mp
  apply qbar_of_add_mul (y := exp (-(I*x)))
  · rw [mul_comm I, ← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    convert qbar.add_mem hc hc using 1
    ring_nf
  · rw [← exp_add, add_neg_cancel, exp_zero]
    exact qbar.one_mem

theorem MoreExamples.assemblyStep : ExpOverLog → MoreExamples := by
  intro h
  have hi := trans_exp (outside_mul (I_mem_field logField) I_ne_zero h.e_outside)
  refine ⟨trans_real ?_, hi, trans_real ?_⟩
  · push_cast
    refine trans_exp (fun hm => h.e_outside ?_)
    simpa using logField.sub_mem hm pi_mem_logField
  · push_cast
    exact trans_cos hi


section Triangle

open scoped ComplexConjugate

theorem conj_mem_qbar {z : ℂ} (hz : z ∈ qbar) : conj z ∈ qbar :=
  (show IsIntegral ℚ z from hz).map (conjAe.restrictScalars ℚ).toAlgHom

/-- The angle between two sides of an algebraic-sided triangle. -/
theorem triangle_angle {z w r : ℂ} (hz : z * conj z ∈ qbar) (hw : w * conj w ∈ qbar)
    (hr : r * conj r ∈ qbar) (he : z + w + r = 0) :
    z * conj w ∈ qbar := by
  apply qbar_of_add_mul (y := w * conj z)
  · rw [show z * conj w + w * conj z =
        r * conj r - z * conj z - w * conj w by
      rw [(eq_neg_of_add_eq_zero_right he), map_neg, map_add]; ring]
    exact qbar.sub_mem (qbar.sub_mem hr hz) hw
  · rw [show z * conj w * (w * conj z) = z * conj z * (w * conj w) by ring]
    exact qbar.mul_mem hz hw

private theorem qmul {x : ℂ} (a : qbar) (hx : x * conj x ∈ qbar) :
    (a : ℂ) * x * conj (a * x) ∈ qbar := by
  rw [map_mul, mul_mul_mul_comm]
  exact qbar.mul_mem (qbar.mul_mem a.prop (conj_mem_qbar a.prop)) hx

private theorem triangle_coeff {x y r : ℂ}
    (hx : x * conj x ∈ qbar) (hy : y * conj y ∈ qbar) (ht : Transcendental ℚ (x * conj y))
    (a b : qbar) (hr : r * conj r ∈ qbar) (he : a * x + b * y + r = 0) :
    a = 0 ∨ b = 0 := by
  by_contra! hn
  have h := triangle_angle (qmul a hx) (qmul b hy) hr he
  rw [map_mul, mul_mul_mul_comm] at h
  refine outside_mul (qbar.mul_mem a.prop (conj_mem_qbar b.prop))
    (mul_ne_zero (by exact_mod_cast hn.1) (by simpa using hn.2)) ?_ h
  exact fun hm => ht (mem_algebraicClosure_iff.mp hm)


private theorem two_coeff {x : ℂ} (hx : Transcendental ℚ x) (a b : qbar)
    (he : (a : ℂ) + b * x = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    refine outside_mul b.prop (by exact_mod_cast hn) (fun hm => hx (mem_algebraicClosure_iff.mp hm)) ?_
    rw [eq_neg_of_add_eq_zero_right he]
    exact qbar.neg_mem a.prop
  exact ⟨Subtype.ext (by simpa [hb] using he), hb⟩

theorem triangle_li {x y : ℂ}
    (hx : x * conj x ∈ qbar) (hy : y * conj y ∈ qbar)
    (htx : Transcendental ℚ x) (hty : Transcendental ℚ y)
    (ht : Transcendental ℚ (x * conj y)) :
    LinearIndependent qbar ![1, x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro a he
  rw [Fin.sum_univ_three] at he
  change (a 0 : ℂ) * 1 + a 1 * x + a 2 * y = 0 at he
  rw [mul_one] at he
  rcases triangle_coeff hx hy ht (a 1) (a 2)
    (qbar.mul_mem (a 0).prop (conj_mem_qbar (a 0).prop)) (by linear_combination he) with h|h
  · obtain ⟨ha, hb⟩ := two_coeff hty (a 0) (a 2) (by simpa [h] using he)
    intro i
    fin_cases i <;> assumption
  · obtain ⟨ha, hb⟩ := two_coeff htx (a 0) (a 1) (by simpa [h] using he)
    intro i
    fin_cases i <;> assumption


theorem ThreeTerms.assemblyStep : ExpOverLog → ThreeTerms := by
  intro h
  have ht (m n : ℤ) (hne : m ≠ 0 ∨ n ≠ 0) :=
    trans_exp (outside_mul (I_mem_field logField) I_ne_zero (h.outside_quadratic m n hne))
  apply triangle_li
  · simp [← exp_conj, ← exp_add]
  · simp [← exp_conj, ← exp_add]
  · simpa using ht 1 0 (by decide)
  · simpa using ht 0 1 (by decide)
  · simpa [← exp_conj, ← exp_add, mul_add] using ht 1 (-1) (by decide)

end Triangle

theorem log_two_mem_logField : (Real.log 2 : ℂ) ∈ logField :=
  mem_logField (by rw [← ofReal_exp, Real.exp_log (by norm_num)]; simp)

theorem exp_exp_product_eq (m n : ℤ) :
    (↑((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) : ℂ) =
      exp (m * exp 1 + n * (Real.log 2 * exp 1)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_mul,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  rw [exp_add, exp_int_mul, exp_int_mul]

theorem ExpOverLog.ee_outside (h : ExpOverLog) (hl : TauAndLogs)
    (m n : ℚ) (hne : m ≠ 0 ∨ n ≠ 0) :
    m * exp 1 + n * (Real.log 2 * exp 1) ∉ logField := by
  rw [← mul_assoc, ← add_mul]
  apply outside_mul _ _ h.e_outside
  · exact logField.add_mem (by simp) (logField.mul_mem (by simp) log_two_mem_logField)
  · intro he
    obtain ⟨hm, hn⟩ := two_coeff (hl.log_two.of_tower_top ℚ)
      m n (by push_cast; exact he)
    apply (not_or.mpr ⟨not_not.mpr (by exact_mod_cast hm),
      not_not.mpr (by exact_mod_cast hn)⟩) hne


theorem ExpExpProduct.assemblyStep : ExpOverLog → TauAndLogs → ExpExpProduct := by
  intro h hl m n hne
  apply trans_real
  rw [exp_exp_product_eq]
  apply trans_exp
  simpa using h.ee_outside hl m n (by exact_mod_cast hne)

theorem ExpExp.assemblyStep : ExpExpProduct → ExpExp := by
  intro h
  constructor
  · simpa using h 1 0 (by decide)
  · simpa using h 0 1 (by decide)

end OAI.NumberTheory.Transcendence.Exponential
