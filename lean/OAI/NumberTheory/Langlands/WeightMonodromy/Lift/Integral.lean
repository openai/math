module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Algebra.Polynomial.Div

/-!
# Integral polynomials

Auxiliary polynomial API for arithmetic tubes. Our coefficients will
typically be in the ring of integers of the (algebraic) maximal
unramified extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial

variable {K : Type} [NormedField K] {R : Subring K}

/-- Evaluate, with coefficients from a subring. -/
def ev (x : K) : R[X] →+* K :=
  eval₂RingHom R.subtype x

lemma eval_map_subtype (P : R[X]) (x : K) : (P.map R.subtype).eval x = ev x P :=
  eval_map _ _

lemma ev_comp (P Q : R[X]) (x : K) : ev x (P.comp Q) = ev (ev x Q) P :=
  eval₂_comp _

lemma ev_at_zero (P : R[X]) : ev 0 P = (P.coeff 0 : K) :=
  eval₂_at_zero _

@[simp] lemma ev_C (a : R) (x : K) : ev x (C a) = a :=
  eval₂_C _ _

@[simp] lemma ev_X (x : K) : ev x (X : R[X]) = x :=
  eval₂_X _ _

/-- Integrality of a coefficient subring. -/
def IntCoeffs (R : Subring K) : Prop :=
  ∀ a : R, ‖(a : K)‖ ≤ 1

lemma IntCoeffs.norm_coeff (h : IntCoeffs R) (P : R[X]) (n : ℕ) :
    ‖(P.map R.subtype).coeff n‖ ≤ 1 := by
  rw [coeff_map]
  exact h _

variable [IsUltrametricDist K] {x : K}

lemma IntCoeffs.norm_ev (h : IntCoeffs R) (P : R[X]) (hx : ‖x‖ ≤ 1) :
    ‖ev x P‖ ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hP hQ)
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ev_C, ev_X, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (h _)).trans (pow_le_one₀ (norm_nonneg _) hx)

lemma IntCoeffs.ev_disc (h : IntCoeffs R) (P : R[X]) (hx : ‖x‖ < 1) :
    ‖ev x P‖ < 1 ↔ ‖ev 0 P‖ < 1 := by
  have hd : dist (ev x P) (ev 0 P) < 1 := by
    rw [← P.X_mul_divX_add, map_add, map_add, map_mul, map_mul, ev_X, ev_X, ev_C, ev_C,
      dist_add_right, zero_mul, dist_zero_right, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.norm_ev _ hx.le)).trans_lt hx
  rw [← dist_zero_right, ← dist_zero_right (ev 0 P)]
  exact ⟨fun h' => (dist_triangle_max _ (ev x P) _).trans_lt
      (max_lt ((dist_comm ..).trans_lt hd) h'),
    fun h' => (dist_triangle_max _ _ _).trans_lt (max_lt hd h')⟩

/-- Elementary saturation for an Eisenstein equation. If `π` is a
root in the open disc, then a bound on `P(π)` also holds on points
of the same norm satisfying the equation to the required precision.

Modulo the equation, small value implies divisibility by `X`, so
induct. The hypothesis expresses that the equation's constant term
is a uniformizer. -/
lemma IntCoeffs.ev_sat (h : IntCoeffs R) {π : K}
    (hπ : ‖π‖ < 1) (hπ0 : 0 < ‖π‖) (E : R[X]) (he : ev π E = 0)
    (unif : ∀ a : R, ‖(a : K)‖ < 1 → E.coeff 0 ∣ a) (hx : ‖x‖ = ‖π‖)
    (n : ℕ) (deep : ‖ev x E‖ ≤ ‖π‖ ^ n)
    (P : R[X]) (hp : ‖ev π P‖ ≤ ‖π‖ ^ n) :
    ‖ev x P‖ ≤ ‖π‖ ^ n := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero]
    exact h.norm_ev _ (hx.trans_lt hπ).le
  | succ n ih =>
    have lt := hp.trans_lt (pow_lt_one₀ hπ0.le hπ (Nat.succ_ne_zero n))
    rw [h.ev_disc _ hπ, ev_at_zero] at lt
    obtain ⟨a, ha⟩ := unif _ lt
    have hdvd : X ∣ P - E * C a := by
      rw [X_dvd_iff, coeff_sub, coeff_mul_C, ha, sub_self]
    obtain ⟨Q, hQ⟩ := hdvd
    have eq := sub_eq_iff_eq_add.mp hQ
    have hpow : ‖ev x E‖ ≤ ‖π‖ ^ n :=
      deep.trans (pow_le_pow_of_le_one hπ0.le hπ.le (Nat.le_succ _))
    rw [eq, map_add, map_mul, map_mul, ev_X, he, zero_mul, add_zero, norm_mul, pow_succ',
      mul_le_mul_iff_right₀ hπ0] at hp
    rw [eq, map_add, map_mul, map_mul, ev_X, ev_C]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
    · rw [norm_mul, hx, pow_succ', mul_le_mul_iff_right₀ hπ0]
      exact ih hpow Q hp
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h _)).trans deep

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
