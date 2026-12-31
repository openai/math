module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Partial means -/

section
open Finset

variable {N : ℕ}

/-- Normalized sum over part of the schedule. -/
def avg (s : Finset (Fin N)) (f : Fin N → ℝ) : ℝ := (∑ j ∈ s, f j) / N

variable (s : Finset (Fin N)) (f g : Fin N → ℝ)

theorem avg_add : avg s (fun j => f j + g j) = avg s f + avg s g := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_sub : avg s (fun j => f j - g j) = avg s f - avg s g := by
  simp [avg, sub_div]

theorem avg_mul (t : ℝ) : avg s (fun j => t * f j) = t * avg s f := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_const [NeZero N] (a : ℝ) : avg (univ : Finset (Fin N)) (fun _ => a) = a := by
  simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (by exact_mod_cast NeZero.ne N)

theorem avg_empty : avg ∅ f = 0 := by simp [avg]

variable {s f g} {b : ℝ}

theorem avg_mono (h : ∀ j ∈ s, f j ≤ g j) : avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem le_avg [NeZero N] (h : ∀ j, b ≤ f j) : b ≤ avg univ f :=
  (avg_const _).symm.le.trans (avg_mono fun j _ => h j)

theorem avg_insert {i : Fin N} (hi : i ∉ s) :
    avg (insert i s) f = f i / N + avg s f := by
  rw [avg, sum_insert hi, add_div, avg]

variable [NeZero N]

theorem avg_le (hb : 0 ≤ b) (h : ∀ j ∈ s, f j ≤ b) : avg s f ≤ b := by
  refine (avg_mono h).trans (le_trans ?_ (avg_const (N := N) _).le)
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hb)) (Nat.cast_nonneg _)

theorem avg_cmp (hb : 0 ≤ b) (h : ∀ j ∈ s, f j ≤ g j + b) : avg s f ≤ avg s g + b := by
  refine (avg_mono h).trans ?_
  rw [avg_add]
  exact add_le_add le_rfl (avg_le hb (fun _ _ => le_rfl))

theorem sq_avg : (avg s f)^2 ≤ avg s (fun j => (f j)^2) := by
  have h : avg s (fun j => (2*avg s f) * f j) ≤ avg s (fun j => (f j)^2) + (avg s f)^2 :=
    avg_cmp (sq_nonneg _) fun j _ => by linear_combination sq_nonneg (avg s f - f j)
  rw [avg_mul] at h
  linear_combination h

end

/-! # A step that pays -/

section
open Finset

/-- Telescoping energy increments via maximizing energy minus linear charge.
Return step i and near-maximizer c whose contribution at i is large. -/
theorem record {X : Type*} {N : ℕ} [NeZero N] {a b ε : ℝ}
    {D : X → Prop} {E : Finset (Fin N) → X → ℝ}
    (ha : 0 ≤ a) (he : 0 < ε) (he' : ε ≤ a / N)
    (start : ∀ x, D x → E ∅ x ≤ 0) (finish : ∃ x, D x ∧ 3*a < E univ x)
    (cap : ∀ s x, D x → E s x ≤ b) :
    ∃ i c, D c ∧ 0 ≤ E (Iic i) c ∧ (∀ x, D x → E (Iic i) x ≤ E (Iic i) c + ε) ∧
      a / N ≤ E (Iic i) c - E (Iio i) c := by
  let s (k : ℕ) := univ.filter (fun j : Fin N => j.val < k)
  let r := 2 * (a / N)
  let T : Set ℝ := {z | ∃ k ≤ N, ∃ c, D c ∧ E (s k) c - k * r = z}
  have bound : BddAbove T := by
    refine ⟨b, ?_⟩
    rintro _ ⟨k,_,c,hc,rfl⟩
    exact (sub_le_self _ (by unfold r; positivity)).trans (cap _ _ hc)

  have n : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have high : ε < sSup T ∧ T.Nonempty := by
    obtain ⟨x,hx,h⟩ := finish
    have mem : E (s N) x - N * r ∈ T := ⟨N,le_rfl,x,hx,rfl⟩
    refine ⟨lt_of_lt_of_le ?_ (le_csSup bound mem), _, mem⟩
    rw [show s N = univ from filter_true_of_mem (fun j _ => j.isLt)]
    have : (N:ℝ) * r = 2*a := by unfold r; field_simp
    linarith [div_le_self ha n]
  obtain ⟨_,⟨k,hk,c,hc,rfl⟩,h⟩ := exists_lt_of_lt_csSup high.2 (sub_lt_self _ he)
  have pos : 0 < E (s k) c := by
    linarith [high.1, show 0 ≤ (k:ℝ) * r by unfold r; positivity]
  cases k with
  | zero => exact (not_lt_of_ge (start c hc) (by simpa [s] using pos)).elim
  | succ k =>
    let i : Fin N := ⟨k,hk⟩
    refine ⟨i,c,hc,?_⟩
    have hi : Iic i = s (k+1) := by ext; simp [s, Fin.le_def, i]; omega
    have hj : Iio i = s k := by ext; simp [s, Fin.lt_def, i]
    rw [hi, hj]
    have cap' (j) (hj : j ≤ N) (x) (hx : D x) :
        E (s j) x - j * r ≤ sSup T := le_csSup bound ⟨_,hj,_,hx,rfl⟩
    refine ⟨pos.le, fun x hx => by linarith [cap' _ hk x hx], ?_⟩
    push_cast at h
    linarith [cap' k (by omega) c hc]

end
