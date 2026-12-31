module

public import OAI.NumberTheory.Langlands.EN.FinitePiece
public import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
import OAI.NumberTheory.Langlands.FinLaw.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Miss test and product probabilities

Elementary information inequality in the regime of very small actual miss
probability. Rather than Pinsker, test Shannon deficiency pointwise
against the unnormalized uniform subcode weight half-off on misses.

Product probabilities for a table of independent guesses avoiding a
target. We give the Jensen lower bound (in exponential form) via the
tangent at a global estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

namespace Test
open FinLaw Real

variable {X : Type*} [Finite X] [Nonempty X]

private lemma shannon_miss (p : FinLaw X) (s : Set X) :
    (unif X).prob s / 2 - p.prob s ≤ log (Nat.card X) - p.shannon := by
  let u := unif X
  let n : ℝ := Nat.card X
  have np : 0 < n := by unfold n; exact_mod_cast Nat.card_pos
  let f := s.indicator (fun _ => (1 : ℝ))
  let q a := u a * (1 - f a * 2⁻¹)
  have uq a : 0 < q a ∧ -log (q a) ≤ log n + f a := by
    have eq : u a = n⁻¹ := rfl
    unfold q f
    rw [eq]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, show (1 : ℝ) - 1 * 2⁻¹ = 2⁻¹ by norm_num]
      refine ⟨by positivity, ?_⟩
      rw [log_mul (by positivity) (by norm_num), log_inv, log_inv]
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    · rw [Set.indicator_of_notMem ha]
      simpa using np
  let := Fintype.ofFinite X
  have e : ∑ a, (q a - p a) = -(u.prob s / 2) := by
    rw [Finset.sum_sub_distrib, show ∑ a, p a = 1 from by simpa using (p.expect_univ fun _ => 1).symm]
    unfold q
    rw [← expect_univ, expect_sub, expect_const, expect_mul_const, prob_def]
    unfold f
    ring
  have h : p.expect (fun a => p.info a - (log n + f a)) ≤ -(u.prob s / 2) := by
    rw [← e, expect_univ]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (p.nonneg a).eq_or_lt with h|h
    · rw [← h, zero_mul, sub_zero]
      exact (uq a).1.le
    have t := log_le_sub_one_of_pos (div_pos (uq a).1 h)
    rw [log_div (uq a).1.ne' h.ne', le_sub_iff_add_le, le_div_iff₀ h] at t
    unfold info
    linear_combination t + p a * (uq a).2
  rw [expect_sub, expect_add, expect_const] at h
  change u.prob s / 2 - p.expect f ≤ log n - p.expect p.info
  linarith

lemma miss {A B C : Lab finiteKit} (p : Piece A B) (q : Piece A C)
    (s : Set (B × C)) :
    (unif _).prob s / 2 - (unif A).prob {a | (p a, q a) ∈ s} ≤
      (unif A).mutualInfo p q := by
  let P := (unif A).map (fun a => (p a, q a))
  have eq : P.prob s = (unif A).prob {a | (p a, q a) ∈ s} := prob_map ..
  rw [← eq]
  apply (shannon_miss P s).trans
  rw [Nat.card_prod, Nat.cast_mul, log_mul, mutualInfo, entropy, entropy, p.map_unif, q.map_unif,
    shannon_unif, shannon_unif]
  · exact le_rfl
  all_goals exact_mod_cast Nat.card_pos.ne'

private lemma finish {e : X → ℝ} {S : ℝ} (budget : (unif X).expect e ≤ S)
    {f} (bound : ∀ x, exp (-e x) ≤ f x) : exp (-S) ≤ (unif X).expect f := by
  calc
    _ ≤ exp (-S) * ((S + 1) - (unif X).expect e) :=
      le_mul_of_one_le_right (exp_pos _).le (by linarith)
    _ = (unif X).expect (fun x => exp (-S) * ((S + 1) - e x)) := by
      rw [expect_const_mul, expect_sub, expect_const]
    _ ≤ _ := by
      refine (unif X).expect_mono fun x _ => le_trans ?_ (bound x)
      rw [mul_comm, ← le_div_iff₀ (exp_pos _), ← exp_sub]
      linarith [add_one_le_exp (-e x - -S)]

variable {I J : Type*} [Finite J] [Nonempty J]

private lemma row [Fintype I] (s : I → Set X) {C : ℝ}
    (mass : ∀ i, (Nat.card X : ℝ) ≤ C * Nat.card ↥((s i)ᶜ)) :
    exp (-(C * ∑ i, (unif X).prob (s i))) ≤
      (unif (I → X)).prob {z | ∀ i, z i ∉ s i} := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  have prod :
      (unif (I → X)).prob {z | ∀ i, z i ∉ s i} =
        ∏ i, (unif X).prob (s i)ᶜ := by
    classical
    let f i x := (s i)ᶜ.indicator (fun _ => (1 : ℝ)) x
    change _ = ∏ i, (unif X).expect (f i)
    rw [unif_pi, ← expect_prod_pi, prob_def]
    apply expect_congr
    intro z _
    by_cases h : ∀ i, z i ∉ s i
    · simp [f, h]
    · rw [Set.indicator_of_notMem (by exact h)]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, not_not.mp hi])).symm
  rw [prod]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ?_
  have a : 1 ≤ C * (unif X).prob (s i)ᶜ := by
    rw [prob_unif, ← mul_div_assoc, one_le_div (by exact_mod_cast Nat.card_pos)]
    exact mass i
  rw [prob_compl] at a ⊢
  let z := (unif X).prob (s i)
  change 1 ≤ C * (1 - z) at a
  have h0 : 0 ≤ z := prob_nonneg ..
  have h1 : 0 ≤ 1 - z := sub_nonneg.mpr (prob_le_one ..)
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  change 1 ≤ (1 - z) * exp (C * z)
  linear_combination z * a + (1 - z) * add_one_le_exp (C * z)

lemma avoid [Finite I] (hit : I → J → X → Prop)
    {C K R : ℝ} (cp : 0 ≤ C) (kp : 0 ≤ K)
    (mass : ∀ i j, (Nat.card X : ℝ) ≤ C * Nat.card {x // ¬ hit i j x})
    (sparse : ∀ i x, (Nat.card {j // hit i j x} : ℝ) ≤ K)
    (slots : (Nat.card I : ℝ) ≤ R * Nat.card J) :
    exp (-(C * (R * K))) ≤
      (unif J).expect fun j => (unif (I → X)).prob {z | ∀ i, ¬ hit i j (z i)} := by
  let := Fintype.ofFinite I
  let e i j := (unif X).prob {x | hit i j x}
  have n : 0 < (Nat.card J : ℝ) := by exact_mod_cast Nat.card_pos
  have low i : (unif J).expect (e i) ≤ K / Nat.card J := by
    classical
    have eq : (unif J).expect (e i) =
        (unif X).expect fun x => (unif J).prob {j | hit i j x} := by
      simp only [e, prob_eq_expect, Set.mem_ofPred_eq]
      exact expect_comm (unif J) (unif X) (fun j x => if hit i j x then 1 else 0)
    rw [eq]
    refine (unif X).expect_le fun x _ => ?_
    rw [prob_unif]
    exact div_le_div_of_nonneg_right (sparse i x) n.le
  refine finish (e := fun j => C * ∑ i, e i j) ?_ ?_
  · rw [expect_const_mul, expect_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun i _ => low i)).trans ?_) cp
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ n]
    linear_combination K * slots
  · intro j
    exact row (fun i => {x | hit i j x}) (fun i => mass i j)

variable {Z Q C : Type*} [Finite Z] [Nonempty Z] [Finite Q] [Nonempty Q]
  [Finite C] [Nonempty C]

/-- Extend the product test to unused factors, and average over
residual-letter and controller parameters. -/
lemma extend (m : Q → C → J → Set Z) {r}
    (h : ∀ q c, r ≤ (unif J).expect (fun j => (unif Z).prob (m q c j)))
    (F P : Type*) [Finite F] [Finite P] [Nonempty F] [Nonempty P] :
    r ≤ (unif ((((Z × Q) × F) × P) × (C × J))).prob
      {x | x.1.1.1.1 ∈ m x.1.1.1.2 x.2.1 x.2.2} := by
  classical
  let f q c j := (m q c j).indicator (fun _ => (1 : ℝ))
  rw [prob_def]
  change r ≤ (unif ((((Z × Q) × F) × P) × (C × J))).expect
    (fun x => f x.1.1.1.2 x.2.1 x.2.2 x.1.1.1.1)
  simp only [unif_prod, expect_prod, expect_const]
  rw [expect_comm (unif Z) (unif Q)
    (fun z q => (unif C).expect fun c => (unif J).expect fun j => f q c j z)]
  refine (unif Q).le_expect fun q _ => ?_
  rw [expect_comm (unif Z) (unif C) (fun z c => (unif J).expect fun j => f q c j z)]
  refine (unif C).le_expect fun c _ => ?_
  rw [expect_comm (unif Z) (unif J) (fun z j => f q c j z)]
  exact h q c

end Test
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
