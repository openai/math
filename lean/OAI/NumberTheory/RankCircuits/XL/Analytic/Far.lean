module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Orbit
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Passive

/-!
# The distinguished cusp

`far` is the absolute value corresponding to q-order (`exp` of
minus the order). At level one, show the polynomial description
in terms of j via cancellation of poles. Include a general cancellation
lemma for later use.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries

/-- Exponent-to-magnitude converter. -/
def mag : WithTop ℚ → ℝ := WithTop.recTopCoe 0 (fun x => Real.exp (-x))

lemma mag_top : mag ⊤ = 0 := rfl
lemma mag_coe (x : ℚ) : mag x = Real.exp (-x) := rfl

lemma mag_strictAnti : StrictAnti mag := by
  intro a b h
  cases a <;> cases b
  · exact not_top_lt h |>.elim
  · exact not_top_lt h |>.elim
  · exact Real.exp_pos _
  · rw [mag_coe, mag_coe, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt]
    exact WithTop.coe_lt_coe.mp h

lemma mag_zero : mag 0 = 1 := by
  rw [← WithTop.coe_zero, mag_coe, Rat.cast_zero, neg_zero, Real.exp_zero]

lemma mag_add (a b) : mag (a+b) = mag a * mag b := by
  cases a <;> cases b <;> simp [← WithTop.coe_add, mag_top, mag_coe, mul_comm, Real.exp_add]

lemma mag_nonneg (a) : 0 ≤ mag a := mag_strictAnti.antitone (le_top (a := a))

lemma far_na : IsNonarchimedean (fun x => mag (qxp x).orderTop) := by
  intro x y
  change mag (qxp (x+y)).orderTop ≤ _
  rw [map_add, ← mag_strictAnti.antitone.map_min]
  exact mag_strictAnti.antitone min_orderTop_le_orderTop_add

def far : AbsoluteValue X ℝ where
  toFun x := mag (qxp x).orderTop
  map_mul' x y := by rw [map_mul, orderTop_mul, mag_add]
  nonneg' _ := mag_nonneg _
  eq_zero' _ := by
    rw [← mag_top, mag_strictAnti.injective.eq_iff]; simp
  add_le' x y :=
    (far_na x y).trans (max_le (le_add_of_nonneg_right (mag_nonneg _))
      (le_add_of_nonneg_left (mag_nonneg _)))

lemma far_def (x) : far x = mag (qxp x).orderTop := rfl

lemma far_nonarch : IsNonarchimedean far := far_na

lemma far_const {c} (hc : c ≠ 0) : far (constX c) = 1 := by
  rw [far_def, qxp_constX, C_apply, orderTop_single hc, WithTop.coe_zero, mag_zero]

lemma far_one_coeff {x : X} (h : far x = 1) :
    (qxp x).coeff 0 ≠ 0 ∧ (qxp x).coeff 0 = (qxp x).leadingCoeff := by
  have hx : qxp x ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at h
  rw [far_def, ← mag_zero, mag_strictAnti.injective.eq_iff,
    ← order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h
  rw [← h, leadingCoeff_eq]
  exact ⟨coeff_order_eq_zero.not.mpr hx, rfl⟩

lemma far_sub_coeff {x} (hx : far x ≤ 1) :
    far (x - constX ((qxp x).coeff 0)) < 1 := by
  generalize he : (qxp x).coeff 0 = c
  refine lt_of_le_of_ne ?_ ?_
  · rw [sub_eq_add_neg]
    refine (far_nonarch ..).trans (max_le hx ?_)
    rw [far.map_neg]
    by_cases hc : c = 0
    · simp [hc]
    exact (far_const hc).le
  intro h
  apply (far_one_coeff h).1
  rw [map_sub, qxp_constX, coeff_sub, he, C_apply, coeff_single_same, sub_self]

/-- Magnitude at a simple pole in width N. -/
def notch (N : ℕ) := Real.exp ((N : ℝ)⁻¹)

lemma notch_gt (N : ℕ) [NeZero N] : 1 < notch N :=
  Real.one_lt_exp_iff.mpr (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))

variable {N : ℕ} [NeZero N] {x : X}

lemma Reads.far_eq {s} (h : Reads N x s) (hx : x ≠ 0) :
    far x = notch N ^ (-s.order) := by
  rw [far_def, h, widen_orderTop, ← order_eq_orderTop_of_ne_zero (h.ne.mpr hx),
    WithTop.map_coe, mag_coe, expn_apply, notch, ← Real.rpow_intCast, ← Real.exp_mul]
  push_cast
  ring_nf

lemma far_range (hx : x ∈ full N) (hn : x ≠ 0) : ∃ i : ℤ, far x = notch N ^ i := by
  obtain ⟨s, hs⟩ := reads hx
  exact ⟨_, hs.far_eq hn⟩

lemma Reads.far_le_one {s} (h : Reads N x s) :
    far x ≤ 1 ↔ 0 ≤ s.orderTop := by
  rw [far_def, h, widen_orderTop, ← mag_zero, mag_strictAnti.le_iff_ge]
  cases s.orderTop with
  | top => simp
  | coe i =>
      rw [WithTop.map_coe, WithTop.coe_nonneg, WithTop.coe_nonneg,
        ← (expn_strictMono N).le_iff_le (a := 0) (b := i), map_zero]

lemma far_step (hx : x ∈ full N) (n : ℕ)
    (h : far x < notch N ^ (n+1)) : far x ≤ notch N ^ n := by
  by_cases hn : x = 0
  · rw [hn, map_zero]
    exact pow_nonneg (Real.exp_pos _).le _
  obtain ⟨i, hi⟩ := far_range hx hn
  rw [hi, ← zpow_natCast, zpow_lt_zpow_iff_right₀ (notch_gt N)] at h
  rw [hi, ← zpow_natCast, zpow_le_zpow_iff_right₀ (notch_gt N)]
  omega

open Polynomial hiding X C

/-- Cancel a pole, for any predicate stable under subtraction of the
relevant monomials, with a Liouville property at the base step. -/
lemma polynomial_pole (P : X → Prop) (t : X) (ht : far t = notch N)
    (level : ∀ x, P x → x ∈ full N)
    (sub : ∀ x, P x → ∀ (c : ℂ) (n : ℕ), P (x - constX c * t ^ n))
    (base : ∀ x, P x → far x ≤ 1 → ∃ c, constX c = x)
    (hx : P x) : ∃ p : Polynomial ℂ, aeval t p = x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (far x) (notch_gt N)
  replace hk := hk.le
  induction k generalizing x with
  | zero =>
      rw [pow_zero] at hk
      obtain ⟨c, rfl⟩ := base x hx hk
      exact ⟨Polynomial.C c, aeval_C _ _⟩
  | succ k ih =>
      have hpos : 0 < far t := ht.symm ▸ Real.exp_pos _
      have hp : 0 < far t ^ (k+1) := pow_pos hpos _
      have hn : t ^ (k+1) ≠ 0 := pow_ne_zero _ (far.pos_iff.mp hpos)
      let c := (qxp (x / t ^ (k+1))).coeff 0
      have h₁ : far (x / t ^ (k+1)) ≤ 1 := by
        rw [map_div₀, map_pow, div_le_one hp, ht]; exact hk
      have h₂ : far (x - constX c * t ^ (k+1)) < notch N ^ (k+1) := by
        rw [← ht, ← div_lt_one hp, ← map_pow, ← map_div₀, sub_div,
          mul_div_cancel_right₀ _ hn]
        exact far_sub_coeff h₁
      have h₃ := sub x hx c (k+1)
      obtain ⟨p, he⟩ := ih h₃ (far_step (level _ h₃) k h₂)
      exact ⟨p + Polynomial.C c * Polynomial.X ^ (k+1), by
        rw [map_add, he, map_mul, aeval_C, map_pow, aeval_X, sub_add_cancel]⟩

open ModularForm

lemma order_D : (expansion 1 discriminant).orderTop = ((1 : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · apply orderTop_le_of_coeff_ne_zero
    have he : expansion 1 discriminant = qExpansion 1 discriminant :=
      (has_level_one CuspForm.discriminant).eq
    rw [he, show (1 : ℤ) = ↑(1 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      discriminant_qExpansion_coeff_one]
    exact one_ne_zero
  · have h := weakD.has.zero_iff.mp zeroD
    cases e : (expansion 1 discriminant).orderTop with
    | top => exact le_top
    | coe i =>
        rw [e, WithTop.coe_pos] at h
        rw [WithTop.coe_le_coe]
        omega

lemma order_E4 : (expansion 1 E₄).orderTop = 0 := by
  rw [(has_level_one E₄).eq, ← WithTop.coe_zero]
  refine le_antisymm (orderTop_le_of_coeff_ne_zero ?_) (LaurentSeries.hasOrder_coe _)
  have h : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (show 3 ≤ 4 by decide) ⟨2, rfl⟩
  rw [show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries, h]
  exact one_ne_zero

lemma order_j : (expansion 1 j).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  have he : j * discriminant = (⇑E₄)^3 := by
    funext τ
    exact div_mul_cancel₀ _ (discriminant_ne_zero τ)
  have h := (weakJ.has.mul weakD.has).eq
  rw [he, (weakE4.has.pow 3).eq] at h
  have e := congrArg orderTop h
  rw [orderTop_mul, orderTop_pow, order_E4, smul_zero, order_D] at e
  generalize (expansion 1 j).orderTop = m at e
  cases m with
  | top => simp at e
  | coe m =>
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at e
      exact WithTop.coe_eq_coe.mpr (by omega)

lemma read_jX : Reads 1 jX (expansion 1 j) := .of_shape weakJ

lemma far_jX : far jX = notch 1 := by
  rw [far_def, read_jX, widen_orderTop, order_j, WithTop.map_coe, mag_coe, expn_apply, notch]
  norm_num

lemma far_place : XPlace far :=
  ⟨far_nonarch, fun _ => far_const, jX, by rw [far_jX]; exact notch_gt _⟩

lemma jX_light : Light jX := (works weakJ).light

lemma face_jX : face jX = j := (works weakJ).face_shape

lemma jX_full : jX ∈ full 1 := shape_full weakJ

lemma jX_mem (K : Subfield ℂ) : jX ∈ fiber 1 K :=
  ⟨jX_full, (read_jX.based_iff _).mpr (overJ K.toSubring)⟩

lemma const_of_alg (h : IsAlgebraic ℂ x) : ∃ c, constX c = x := by
  have := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ X)] at this
  exact this

lemma transc_of_pole (h : 1 < far x) : Transcendental ℂ x := by
  intro ha
  obtain ⟨c, rfl⟩ := const_of_alg ha
  by_cases hc : c = 0
  · norm_num [hc] at h
  · rw [far_const hc] at h; exact lt_irrefl _ h

lemma jX_transc : Transcendental ℂ jX :=
  transc_of_pole (by rw [far_jX]; exact notch_gt _)

lemma Light.read (hx : Light x) (hm : x ∈ full N) :
    Reads N x (expansion N (face x)) := by
  have h := Reads.of_shape (hx.weak hm)
  rwa [hx.shape_face] at h

lemma Light.constant_level_one (hx : Light x) (hm : x ∈ full 1) (h : far x ≤ 1) :
    ∃ c, constX c = x := by
  have hw := hx.weak hm
  obtain ⟨c, e⟩ := ModularFormClass.levelOne_weight_zero_const (hw.bundleOne
    (hw.has.bounded_iff.mpr ((hx.read hm).far_le_one.mp h)))
  exact ⟨c, hx.eq (.const _) (by rw [face_const]; exact e) |>.symm⟩

lemma Light.polynomial_level_one (hx : Light x) (hm : x ∈ full 1) :
    ∃ p : Polynomial ℂ, aeval jX p = x :=
  polynomial_pole (fun x => Light x ∧ x ∈ full 1) jX far_jX
    (fun _ h => h.2)
    (fun _ h c n =>
      ⟨h.1.sub ((Light.const c).mul (jX_light.pow n)),
       sub_mem h.2 (mul_mem (constX_mem_full ..) (pow_mem jX_full n))⟩)
    (fun _ h => h.1.constant_level_one h.2) ⟨hx, hm⟩

lemma denom_poly (x : X) : ∃ p : Polynomial ℂ, aeval jX p ≠ 0 ∧ Light (x * aeval jX p) := by
  obtain ⟨d, hd, hl, hn, h⟩ := denominator_one x
  obtain ⟨p, rfl⟩ := hl.polynomial_level_one hd
  exact ⟨p, hn, h⟩

lemma rational_level_one (hm : x ∈ full 1) :
    ∃ p q : Polynomial ℂ, aeval jX q ≠ 0 ∧ x = aeval jX p / aeval jX q := by
  obtain ⟨d, hd, hl, hn, h⟩ := denominator_one x
  obtain ⟨q, rfl⟩ := hl.polynomial_level_one hd
  obtain ⟨p, hp⟩ := h.polynomial_level_one (mul_mem hm hd)
  exact ⟨p, q, hn, (eq_div_iff hn).mpr hp.symm⟩

lemma Light.inv (hx : Light x) (hn : ∀ τ, face x τ ≠ 0) : Light x⁻¹ := by
  obtain ⟨n, _, hw⟩ := hx.works.level
  have h : Weak n 0 (face x)⁻¹ := hw.inv hn
  have w := FieldChart.works h
  refine ⟨_, w, eq_inv_of_mul_eq_one_left ?_⟩
  have e := w.shape_mul hx.works
  rw [hx.shape_face] at e
  have e' : (face x)⁻¹ * face x = 1 := funext fun τ => inv_mul_cancel₀ (hn τ)
  rw [← e, e', shape_one]

lemma far_const_le (c) : far (constX c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  exact (far_const h).le

lemma j_surj : Function.Surjective j := by
  intro c
  by_contra! h
  let x := jX - constX c
  have hm := sub_mem jX_full (constX_mem_full 1 c)
  have hp : 1 < far x := by
    by_contra! e
    have h' := (far_nonarch x (constX c)).trans (max_le e (far_const_le _))
    rw [show x + constX c = jX from sub_add_cancel .., far_jX] at h'
    exact (not_le.mpr (notch_gt _)) h'
  have hx : Light x⁻¹ := (jX_light.sub (.const c)).inv (by
    intro τ
    rw [jX_light.face_sub (.const c), face_const, face_jX]
    exact sub_ne_zero.mpr (h τ))
  obtain ⟨d, hd⟩ := hx.constant_level_one (inv_mem hm)
    (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hp.le)
  exact (not_le.mpr hp) (by simpa only [map_inv₀, hd, inv_inv] using far_const_le d⁻¹)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
