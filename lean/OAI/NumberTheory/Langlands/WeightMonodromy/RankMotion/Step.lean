module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.API
public import OAI.NumberTheory.Langlands.FinLaw.Map
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Site laws: seeds, walks and concentration
-/

@[expose] public section

noncomputable section

/-!
## Smooth site laws

A law is smooth with respect to a kick set if each corresponding shift
changes the law by a small relative amount. Walks preserve smoothness.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Classical

variable {G J : Type*} [AddCommGroup G]

def shift (σ : FinLaw G) (h : G) : FinLaw G := σ.map (· + h)

theorem shift_apply (σ : FinLaw G) (h g) : shift σ h g = σ (g - h) := by
  rw [sub_eq_add_neg]
  exact σ.map_equiv_apply (Equiv.addRight h) g

def step (q : FinLaw J) (k : J → G) (σ : FinLaw G) : FinLaw G :=
  q.bind fun j => shift σ (k j)

/-- Masked shift for a site; translate only if kick is incident. -/
def masked (q : FinLaw J) (k : J → G) (σ : FinLaw G) (j : J) : FinLaw G :=
  shift σ (if q j = 0 then 0 else k j)

def Smooth (δ : ℝ) (S : Set G) (σ : FinLaw G) : Prop :=
  ∀ h ∈ S, ∀ g, σ (g - h) ∈ Set.Icc ((1 - δ) * σ g) ((1 + δ) * σ g)

variable {σ : FinLaw G} {S : Set G} {δ : ℝ}

theorem Smooth.shift (hs : Smooth δ S σ) (u : G) : Smooth δ S (shift σ u) := by
  intro h hh g
  rw [shift_apply, shift_apply, sub_right_comm]
  exact hs h hh (g - u)

theorem Smooth.step (hs : Smooth δ S σ) (q : FinLaw J) (k : J → G) :
    Smooth δ S (step q k σ) := by
  intro h hh g
  unfold RankMotion.step
  rw [q.bind_apply, q.bind_apply, ← FinLaw.expect_const_mul, ← FinLaw.expect_const_mul]
  exact ⟨q.expect_mono (fun j _ => (hs.shift (k j) h hh g).1),
    q.expect_mono (fun j _ => (hs.shift (k j) h hh g).2)⟩

theorem step_apply (σ : FinLaw G) (q : FinLaw J) (k : J → G) (g : G) :
    step q k σ g = q.expect (fun j => masked q k σ j g) :=
  q.expect_congr fun j hj => by rw [masked, ite_eq_right (q.pos hj).ne']

theorem Smooth.masked_bound (hs : Smooth δ S σ) (hδ : 0 ≤ δ)
    (q : FinLaw J) (k : J → G) (hk : ∀ j, q j ≠ 0 → k j ∈ S) (j g) :
    masked q k σ j g ∈ Set.Icc ((1 - δ) * σ g) ((1 + δ) * σ g) := by
  rw [masked, shift_apply]
  split_ifs with h
  · rw [sub_zero]
    have hp := mul_nonneg hδ (σ.nonneg g)
    constructor <;> linarith only [hp]
  · exact hs _ (hk j h) g

def after (q : FinLaw J) (k : J → G) (σ : FinLaw G) : ℕ → FinLaw G
  | 0 => σ
  | n+1 => step q k (after q k σ n)

theorem Smooth.after (hs : Smooth δ S σ) (q : FinLaw J) (k : J → G) (R) :
    Smooth δ S (after q k σ R) := by
  induction R with
  | zero => exact hs
  | succ _ ih => exact ih.step q k

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

/-!
## Seeding a walk: smooth laws supported mostly on short words

Use exponentially decaying weight with respect to word length. This costs
only the cardinality of the group. Truncate the length at the short-word cutoff.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Finset
open scoped Classical

variable {G : Type}

/-- Normalize finite weights. -/
theorem exists_weighted [Fintype G] (w : G → ℝ) (hn : ∀ g, 0 ≤ w g)
    (ht : 0 < ∑ g, w g) :
    ∃ μ : FinLaw G, ∀ g, μ g * (∑ x, w x) = w g := by
  let m g := w g / (∑ x, w x)
  have hone : ∑ g, m g = 1 := by
    unfold m
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ ht.ne'
  exact ⟨FinLaw.ofFintype m (fun g => div_nonneg (hn g) ht.le) hone,
    fun _ => div_mul_cancel₀ _ ht.ne'⟩

/-- Condition with loss at most `τ`. -/
theorem exists_conditioned [Fintype G] {μ : FinLaw G} {τ : ℝ} (hτ : τ < 1)
    {P : G → Prop} (h : μ.prob {g | ¬ P g} ≤ τ) :
    ∃ ν : FinLaw G, (∀ g ∈ ν.support, P g) ∧ ∀ g, (1 - τ) * ν g ≤ μ g := by
  let w g := if P g then μ g else 0
  have hn (g) : 0 ≤ w g := by
    unfold w
    split
    · exact μ.nonneg _
    · exact le_rfl
  have hb : 1 - τ ≤ ∑ g, w g := by
    rw [sub_le_comm, ← μ.sum_one_univ, ← sum_sub_distrib]
    apply le_trans _ h
    rw [μ.prob_eq_expect, μ.expect_univ]
    apply sum_le_sum
    intro g _
    simp only [Set.mem_ofPred_eq, w, ite_not]
    split
    · rw [sub_self, mul_zero]
    · rw [sub_zero, mul_one]
  have ht := (sub_pos.mpr hτ).trans_le hb
  obtain ⟨ν, hν⟩ := exists_weighted w hn ht
  refine ⟨ν, ?_, ?_⟩
  · intro g hg
    by_contra hnot
    exact (mul_pos (ν.pos hg) ht).ne' ((hν g).trans (ite_eq_right hnot))
  · intro g
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_left hb (ν.nonneg g)).trans
    rw [hν]
    simp only [w]
    split
    · exact le_rfl
    · exact μ.nonneg _

variable [AddCommGroup G]

theorem Short.zero (S : Set G) (M : ℕ) : Short M S 0 :=
  ⟨0, Fin.elim0, Nat.zero_le _, fun l => Fin.elim0 l, by rw [Fin.sum_univ_zero]⟩

theorem Short.extend {S : Set G} {M : ℕ} {g h : G} (hg : Short M S g) (hh : h ∈ S) :
    Short (M + 1) S (g + h) := by
  obtain ⟨n, a, hn, ha, rfl⟩ := hg
  refine ⟨n + 1, Fin.cons h a, Nat.succ_le_succ hn, ?_, ?_⟩
  · exact Fin.cases hh ha
  · rw [Fin.sum_univ_succ, add_comm]
    rfl

private theorem exists_length (S : Set G) (M : ℕ) :
    ∃ d : G → ℕ, d 0 = 0 ∧ (∀ g, ¬ Short M S g → d g = M) ∧
      ∀ g h, h ∈ S → d (g + h) ≤ d g + 1 := by
  have h (g) : ∃ n, Short n S g ∨ n = M := ⟨M, Or.inr rfl⟩
  let d g := Nat.find (h g)
  have hd (g) : Short (d g) S g ∨ d g = M := Nat.find_spec (h g)
  have hu (g) : d g ≤ M := Nat.find_min' (h g) (Or.inr rfl)
  refine ⟨d, Nat.eq_zero_of_le_zero (Nat.find_min' (h 0) (Or.inl (Short.zero ..))), ?_, ?_⟩
  · intro g hn
    refine (hd g).resolve_left ?_
    rintro ⟨n, a, ha, hb, hc⟩
    exact hn ⟨n, a, ha.trans (hu g), hb, hc⟩
  · intro g k hk
    rcases hd g with hg | hg
    · exact Nat.find_min' (h _) (Or.inl (hg.extend hk))
    · rw [hg]
      exact (hu _).trans (Nat.le_succ _)

theorem exists_seed [Fintype G] (S : Set G) (hS : ∀ g ∈ S, -g ∈ S)
    {δ τ : ℝ} (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) {M : ℕ}
    (hc : Nat.card G ≤ τ * (1 + δ) ^ M) :
    ∃ σ : FinLaw G, Smooth δ S σ ∧ σ.prob {g | ¬ Short M S g} ≤ τ := by
  obtain ⟨d, h0, hM, hadj⟩ := exists_length S M
  let w g := (1 + δ) ^ (M - d g)
  have hp : 0 < 1 + δ := add_pos_of_pos_of_nonneg zero_lt_one hδ
  have hn (g) : 0 ≤ w g := pow_nonneg hp.le _
  have hb : (1 + δ) ^ M ≤ ∑ g, w g := by
    have : w 0 = (1 + δ) ^ M := by unfold w; rw [h0, Nat.sub_zero]
    rw [← this]
    exact single_le_sum (fun g _ => hn g) (mem_univ _)
  have ht := (pow_pos hp M).trans_le hb
  obtain ⟨σ, hσ⟩ := exists_weighted w hn ht
  have hu (g k) (hk : k ∈ S) : σ g ≤ (1 + δ) * σ (g + k) := by
    apply le_of_mul_le_mul_right _ ht
    rw [mul_assoc, hσ, hσ]
    unfold w
    rw [← pow_succ']
    exact pow_le_pow_right₀ (le_add_of_nonneg_right hδ)
      (by have := hadj g k hk; omega)
  refine ⟨σ, ?_, ?_⟩
  · intro k hk g
    constructor
    · apply le_of_mul_le_mul_left _ hp
      rw [sub_eq_add_neg (a := g)]
      apply le_trans _ (hu g (-k) (hS k hk))
      linarith only [mul_nonneg (sq_nonneg δ) (σ.nonneg g)]
    · simpa only [sub_add_cancel] using hu (g - k) k hk
  · apply le_of_mul_le_mul_right _ ht
    apply le_trans _ (hc.trans (mul_le_mul_of_nonneg_left hb hτ))
    have hc' : (Nat.card G : ℝ) = ∑ _g : G, (1 : ℝ) := by simp
    rw [σ.prob_eq_expect, σ.expect_univ, sum_mul,
      hc']
    apply sum_le_sum
    intro g _
    simp only [Set.mem_ofPred_eq]
    split
    · rename_i hg
      rw [mul_one, hσ]
      unfold w
      rw [hM g hg, Nat.sub_self, pow_zero]
    · rw [mul_zero, zero_mul]
      exact zero_le_one

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

/-!
## Typical terminal words

A quadratic deviation bound. Induct backwards on payoff functions, to avoid
explicit laws on trajectories.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Finset
open scoped Classical

variable {G J D : Type}

private theorem mean_sq (q : FinLaw J) (z : J → ℝ) (a : ℝ) :
    q.expect (fun j => (a + z j - q.expect z) ^ 2) ≤
      a ^ 2 + q.expect (fun j => z j ^ 2) := by
  calc
    _ = q.expect (fun j => (a - q.expect z) ^ 2 + 2 * (a - q.expect z) * z j + z j ^ 2) :=
      q.expect_congr fun _ _ => by ring
    _ ≤ _ := by
      rw [q.expect_add, q.expect_add, q.expect_const, q.expect_const_mul]
      linarith only [sq_nonneg (q.expect z)]

variable [Fintype D]

private def varianceCost (q : FinLaw J) (z : J → D → ℝ) : ℝ :=
  ∑ d, q.expect (fun j => (z j d) ^ 2)

private def energy (q : FinLaw J) (z : J → D → ℝ) {R : ℕ} (a : Fin R → J) : ℝ :=
  ∑ d, ((∑ l, z (a l) d) - R * q.expect (fun j => z j d)) ^ 2

private theorem mean_energy (q : FinLaw J) (z : J → D → ℝ) {R : ℕ} (a : Fin R → J) :
    q.expect (fun j => energy q z (Fin.cons j a)) ≤ energy q z a + varianceCost q z := by
  simp only [energy, varianceCost, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Nat.cast_add, Nat.cast_one]
  rw [FinLaw.expect_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d _
  apply le_trans _ (mean_sq q (fun j => z j d) _)
  exact q.expect_mono fun j _ => le_of_eq (by ring)

variable [AddCommGroup G]

private theorem mean_step (σ : FinLaw G) (q : FinLaw J) (k : J → G) (f : G → ℝ) :
    (step q k σ).expect f = σ.expect (fun g => q.expect (fun j => f (g + k j))) := by
  simp only [step, shift, FinLaw.expect_bind, FinLaw.expect_map]
  exact q.expect_comm σ (fun j g => f (g + k j))

/-- Compare a terminal payoff with the cost of the starting word plus
the quadratic deviation along any path. -/
private theorem bellman (σ : FinLaw G) (q : FinLaw J) (k : J → G)
    (z : J → D → ℝ) (R : ℕ) (f w : G → ℝ)
    (h : ∀ g (a : Fin R → J), (∀ l, q (a l) ≠ 0) →
      f (g + ∑ l, k (a l)) ≤ w g + energy q z a) :
    (after q k σ R).expect f ≤ σ.expect w + R * varianceCost q z := by
  induction R generalizing f w with
  | zero =>
    rw [after, Nat.cast_zero, zero_mul, add_zero]
    exact σ.expect_mono fun g _ => by
      simpa [energy] using h g Fin.elim0 (fun l => Fin.elim0 l)
  | succ R ih =>
    rw [after, mean_step]
    refine (ih _ (fun g => w g + varianceCost q z) ?_).trans_eq ?_
    · intro g a ha
      have h' : q.expect (fun j => f ((g + ∑ l, k (a l)) + k j)) ≤
          q.expect (fun j => w g + energy q z (Fin.cons j a)) := by
        apply q.expect_mono
        intro j hj
        have hl : ∀ l : Fin (R + 1), q ((Fin.cons j a : Fin (R + 1) → J) l) ≠ 0 :=
          Fin.cases (q.pos hj).ne' ha
        simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          add_comm (k j), ← add_assoc] using h g (Fin.cons j a) hl
      apply h'.trans
      rw [FinLaw.expect_add, FinLaw.expect_const]
      linarith only [mean_energy q z a]
    · rw [FinLaw.expect_add, FinLaw.expect_const, Nat.cast_succ]
      ring

theorem prob_terminal [Fintype J] {σ : FinLaw G} {τ : ℝ} {M : ℕ} {S : Set G}
    (hs : σ.prob {g | ¬ Short M S g} ≤ τ)
    (q : FinLaw J) (k : J → G) (z : J → D → ℝ) (R : ℕ)
    {r : ℝ} (hr : 0 < r) (hz : R * ∑ d, ∑ j, q j * (z j d) ^ 2 ≤ τ * r ^ 2) :
    (after q k σ R).prob {g | ¬ Terminal M R S q k z r g} ≤ 2 * τ := by
  have hv : R * varianceCost q z ≤ τ * r ^ 2 := by
    simpa only [varianceCost, FinLaw.expect_univ] using hz
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  rw [two_mul τ, add_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) hv)
  rw [FinLaw.prob_eq_expect, FinLaw.prob_eq_expect, ← FinLaw.expect_mul_const,
    ← FinLaw.expect_mul_const]
  apply bellman
  intro g a ha
  have he : 0 ≤ energy q z a := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Set.mem_ofPred_eq, ite_not]
  by_cases hg : Short M S g
  · rw [ite_eq_left hg, zero_mul, zero_add]
    by_cases hsmall : energy q z a < r ^ 2
    · have ht : Terminal M R S q k z r (g + ∑ l, k (a l)) := by
        refine ⟨g, a, hg, ha, rfl, fun d => ?_⟩
        apply le_of_sq_le_sq _ hr.le
        rw [sq_abs, ← q.expect_univ (fun j => z j d)]
        unfold energy at hsmall
        apply le_trans _ hsmall.le
        exact single_le_sum
          (fun d _ => sq_nonneg ((∑ l, z (a l) d) - R * q.expect (fun j => z j d))) (mem_univ d)
      rw [ite_eq_left ht, zero_mul]
      exact he
    · split
      · rw [zero_mul]
        exact he
      · rw [one_mul]
        exact le_of_not_gt hsmall
  · rw [ite_eq_right hg, one_mul]
    apply le_trans _ (le_add_of_nonneg_right he)
    split
    · rw [zero_mul]; exact sq_nonneg _
    · rw [one_mul]

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
