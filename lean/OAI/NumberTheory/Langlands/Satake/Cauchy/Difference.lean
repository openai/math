module

public import OAI.NumberTheory.Langlands.Satake.Cauchy.Series
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Negative differences on alternating functions

The elementary increment recurrence implies an order n scalar recurrence
in each coordinate with characteristic roots A. The symmetric decrement
operator with parameter b preserves this recurrence with b removed.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Satake.Cauchy

open Extensions

variable {n : ℕ}

/-- r in position i. -/
def spot (i : Fin n) (r : ℕ) : Vec n := Pi.single i (r:ℤ)

/-- Symmetric decrement operator, product of the individual `1 - b S_i^-`. -/
def down (b : ℂ) (G : Vec n → ℂ) (x : Vec n) : ℂ :=
  ∑ J : Finset (Fin n), (-b)^J.card * G (x - inc J)

/-- Scalar recurrence at x, position i. -/
def diff (A : Multiset ℂ) (G : Vec n → ℂ) (x : Vec n) (i : Fin n) : ℂ :=
  ∑ r ∈ range (A.card + 1), (-1)^r * A.esymm r * G (x - spot i r)

/-- Inductive conditions for the Cauchy identity. -/
structure Kernel (A : Multiset ℂ) (G : Vec n → ℂ) : Prop where
  nn (x) (hx : ¬ 0 ≤ x) : G x = 0
  isAlt : IsAlt G
  diff_zero (x : Vec n) (i : Fin n) (hx : (n:ℤ) ≤ x i) : diff A G x i = 0

lemma subsets_card {M : Type*} [AddCommMonoid M] (f : ℕ → Finset (Fin n) → M) :
    ∑ J : Finset (Fin n), f J.card J =
      ∑ r ∈ range (n+1), ∑ J ∈ univ.powersetCard r, f r J := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun J hJ => ?_
  rw [(mem_powersetCard.mp hJ).2]

private lemma split_subsets (i : Fin n) (f : Finset (Fin n) → ℂ) :
    ∑ J, f J = ∑ J ∈ (univ.erase i).powerset, (f J + f (insert i J)) := by
  simpa [sum_add_distrib] using sum_powerset_insert (notMem_erase i univ) f

lemma spot_zero (i : Fin n) : spot i 0 = 0 := by simp [spot]

lemma spot_nn (i : Fin n) (r) : 0 ≤ spot i r := by
  intro j; by_cases h : j = i <;> simp [spot, h]

lemma wt_spot (i : Fin n) (r) : wt (spot i r) = r := by
  simp [spot, wt, Pi.single_apply]

lemma spot_succ (i : Fin n) (r) : spot i (r+1) = spot i r + spot i 1 := by
  ext j; by_cases h : j = i <;> simp [spot, h]

lemma inc_insert {i : Fin n} {J} (hi : i ∉ J) :
    inc (insert i J) = inc J + spot i 1 := by
  ext j; by_cases h : j = i <;> simp [inc, spot, h, hi]

private lemma cancel (G : Vec n → ℂ) (x) (i : Fin n) :
    ∑ r ∈ range (n+1), (-1)^r * up r G (x - spot i r) = 0 := by
  unfold up
  simp_rw [mul_sum]
  rw [← subsets_card, split_subsets i]
  refine sum_eq_zero fun J hJ => ?_
  have hi : i ∉ J := notMem_mono (mem_powerset.mp hJ) (notMem_erase _ _)
  have he : x - spot i J.card - spot i 1 + (inc J + spot i 1) =
      x - spot i J.card + inc J := by abel
  rw [card_insert_of_notMem hi, inc_insert hi, spot_succ, ← sub_sub, he]
  simp [pow_succ]

lemma sub_spot_nn {x : Vec n} (hn : 0 ≤ x) {i : Fin n} {r}
    (hr : (r:ℕ) ≤ x i) : 0 ≤ x - spot i r := by
  intro j
  rw [Pi.zero_apply, Pi.sub_apply, sub_nonneg]
  by_cases h : j = i
  · simpa [spot, h] using hr
  · simpa [spot, h] using hn j

variable {A : Multiset ℂ} {g G : Vec n → ℂ}

lemma Series.kernel (h : Series A g) : Kernel A (alt (tr g)) where
  nn := h.alt_nn
  isAlt := isAlt_alt _
  diff_zero x i hx := by
    by_cases hn : 0 ≤ x
    · rw [diff, h.card, ← cancel (alt (tr g)) x i]
      refine sum_congr rfl fun r hr => ?_
      have := mem_range.mp hr
      rw [h.alt_up (sub_spot_nn hn (by omega)) _ (by omega), mul_assoc]
    · refine sum_eq_zero fun r _ => ?_
      rw [h.alt_nn, mul_zero]
      exact fun h' => hn ((spot_nn i r).trans (sub_nonneg.mp h'))

lemma diff_cons (b : ℂ) (A : Multiset ℂ) (G : Vec n → ℂ) (x) (i : Fin n) :
    diff (b ::ₘ A) G x i = diff A G x i - b * diff A G (x - spot i 1) i := by
  simp only [diff]
  rw [Multiset.card_cons, mul_sum]
  let f (r : ℕ) := (-1)^r * A.esymm r * G (x - spot i r)
  have hf : ∑ r ∈ range (A.card + 1), f r =
      ∑ r ∈ range (A.card + 1 + 1), f r := by
    rw [sum_range_succ _ (A.card+1)]
    simp [f, Multiset.esymm_of_card_lt]
  rw [hf, sum_range_succ' _ (A.card+1), sum_range_succ' f,
    add_sub_right_comm, ← sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun r _ => ?_) (by simp [f])
  dsimp [f]
  rw [pow_succ, Multiset.esymm_cons_succ, spot_succ, ← sub_sub, sub_right_comm]
  ring

private lemma diff_down (b : ℂ) (A : Multiset ℂ) (G : Vec n → ℂ) (x) (i : Fin n) :
    diff A (down b G) x i =
      ∑ J : Finset (Fin n), (-b)^J.card * diff A G (x - inc J) i := by
  simp only [diff, down, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_congr rfl fun r _ => ?_
  rw [sub_right_comm, mul_left_comm]

lemma Kernel.step {b : ℂ} (h : Kernel (b ::ₘ A) G) : Kernel A (down b G) where
  nn x hx := by
    refine sum_eq_zero fun J _ => ?_
    rw [h.nn, mul_zero]
    exact fun h' => hx ((inc_nn J).trans (sub_nonneg.mp h'))
  isAlt x σ := by
    rw [down, down, mul_sum]
    refine Fintype.sum_equiv σ.finsetCongr _ _ fun J => ?_
    rw [inc_perm σ J, mul_left_comm (sgn σ), ← h.isAlt]
    rw [show (σ.finsetCongr J).card = J.card by simp]
    rfl
  diff_zero x i hx := by
    rw [diff_down, split_subsets i]
    refine sum_eq_zero fun J hJ => ?_
    have hi : i ∉ J := notMem_mono (mem_powerset.mp hJ) (notMem_erase _ _)
    have he := h.diff_zero (x - inc J) i (by simpa [inc, hi])
    rw [diff_cons, sub_eq_zero] at he
    rw [card_insert_of_notMem hi, inc_insert hi, ← sub_sub, he, pow_succ]
    ring

lemma Kernel.step_stair (h : Kernel A G) (b : ℂ) :
    down b G (stair n) = G (stair n) := by
  rw [down, sum_eq_single ∅]
  · simp [inc_empty]
  · intro J _ hj
    have hw : wt (stair n - inc J) < wt (stair n) := by
      rw [wt_sub, wt_inc]
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hj)
      omega
    by_cases hn : 0 ≤ stair n - inc J
    · rw [h.isAlt.vanish, mul_zero]
      intro hi
      obtain ⟨σ,hs⟩ := exists_strict hn hi
      exact hw.not_ge (by simpa only [wt_perm] using hs.wt)
    · rw [h.nn _ hn, mul_zero]
  · simp

lemma Kernel.nil (h : Kernel 0 G) {x} (hx : Strict x) (hne : x ≠ stair n) :
    G x = 0 := by
  obtain ⟨i,hi⟩ := hx.big hne
  simpa [diff, spot_zero] using h.diff_zero x i hi

end OAI.NumberTheory.Langlands.Satake.Cauchy
