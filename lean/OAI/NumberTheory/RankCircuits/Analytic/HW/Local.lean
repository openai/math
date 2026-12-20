module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Polynomial

abbrev pFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] pFact

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : ℤ[X] :=
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

lemma res_card (p : Nat.Primes) : Nat.card (IsLocalRing.ResidueField (PadicInt p.val)) = p.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)


private lemma quad {p a : ℝ} {z : ℂ} (hp : 1 < p) (ha : |a| ≤ p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (a:ℂ)*z + p*z^2 ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [pow_two] at hr hi
  have h₁ := Complex.abs_re_le_norm z
  by_cases him : z.im = 0
  · rw [him] at hr
    cash [|a| * |z.re|]
  have hr' : 2*p*z.re = a := by cash only [hi, him]
  have hs : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm]; rfl
  have hnorm : p*‖z‖^2 = 1 := by rw [← hr'] at hr; cash only [hr, hs]
  have hle : p*‖z‖ ≤ 1 := by cash only [hp, hz]
  have : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  rw [sq, ← mul_assoc] at hnorm
  exact (not_le_of_gt this) (hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hle))


lemma den_ne (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    den E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hz1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den lp WeierstrassCurve.localPolynomial
  rw [res_card]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero ((res_card p).symm ▸ p.property.ne_zero)
    have h := VC.point_card_bound W
    rw [res_card] at h
    have ha : |(p.val : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ p.val := by cash
    simpa [W, eval₂_mul] using quad hp ha hz

  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hz1
      simp at hz1
    split
    · rw [eval₂_add, eval₂_one, eval₂_X]
      intro h
      rw [eq_neg_of_add_eq_zero_right h] at hz1
      simp at hz1
    · simp

lemma basePow_eq (p : Nat.Primes) (s : ℂ) :
    basePow p s = Complex.exp ((Real.log p.val : ℂ) * -s) := by
  rw [basePow, Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero),
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

lemma localFactor_reg (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (fun z => localFactor E z p) s ∧ localFactor E s p ≠ 0 := by
  refine ⟨AnalyticAt.inv ?_ (den_ne E p hs), inv_ne_zero (den_ne E p hs)⟩
  change AnalyticAt ℂ (den E p) s
  rw [show den E p = fun z => _ from funext (den.eq_def E p)]
  simp_rw [eval₂_eq_eval_map, basePow_eq]
  exact Differentiable.analyticAt (by fun_prop) _

/-- The good-factor formula with a specified angle. -/
def Nice (E : WeierstrassCurve ℚ) (p : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ s, den E p s =
    1 - ((2 * Real.sqrt p.val * Real.cos θ : ℝ) : ℂ) * basePow p s + p.val * (basePow p s)^2

end OAI.NumberTheory.RankCircuits.HW
