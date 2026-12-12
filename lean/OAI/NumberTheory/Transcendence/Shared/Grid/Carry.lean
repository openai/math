module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Carries in finite orbits

Suppose a permutation advances residues mod n by a displacement
which is constant along orbits. Then, writing each residue as its
standard representative, and even after taking a further low digit
of length q ≤ n (no divisibility needed), the digit advances exactly
except on a small set.

This avoids having to know that the residues are uniformly distributed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Carry
open Fintype

variable {X ι : Type*} {n : ℕ}

/-- First take the representative in `[0,n)`, then reduce mod q. -/
def low (q : ℕ) (a : ZMod n) : ℤ := (a.val : ℤ) % q

theorem low_nonneg {q : ℕ} (hq : 0 < q) (a : ZMod n) : 0 ≤ low q a :=
  Int.emod_nonneg _ (by omega)

theorem low_lt {q : ℕ} (hq : 0 < q) (a : ZMod n) : low q a < q :=
  Int.emod_lt_of_pos _ (by omega)

variable [NeZero n]

theorem low_self (a : ZMod n) : low n a = a.val :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.val_lt)

private def score (q : ℕ) (a : ZMod n) : ℤ :=
  2 * a.val + low q a

private theorem gap {m d : ℤ} (hd : -m < d) (hv : m ∣ d) : d = 0 ∨ m ≤ d := by
  rcases lt_trichotomy d 0 with h | h | h
  · have := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hv)
    omega
  · exact .inl h
  · exact .inr (Int.le_of_dvd h hv)

private theorem score_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) {d : ℤ} (hd : 0 ≤ d) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * d + score q a - score q b := by
  unfold score
  have dv : (n : ℤ) ∣ (a.val : ℤ) + d - b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [he]
  have hb := b.val_lt
  have hb' := low_lt hq b
  have ha := low_nonneg hq a
  rcases gap (by omega) dv with h|h
  · have dv' : (q : ℤ) ∣ low q a + d - low q b := by
      rw [show low q a + d - low q b =
        (b.val - low q b) - (a.val - low q a) by omega]
      exact dvd_sub Int.dvd_self_sub_emod Int.dvd_self_sub_emod
    rcases gap (by omega) dv' with g|g <;> split_ifs <;> omega
  · split_ifs <;> omega

private def bias (q : ℕ) (a : ZMod n) (d : ℤ) :=
  if 0 ≤ d then score q a else -(score q a)

private theorem bias_bound {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    (a b : ZMod n) (d : ℤ) (he : a + d = b) :
    (if low q a + d = low q b then (0 : ℤ) else q) ≤
      3 * |d| + bias q a d - bias q b d := by
  by_cases hd : 0 ≤ d
  · simpa [bias, hd, abs_of_nonneg hd] using score_bound hq hqn a b hd he
  · rw [abs_of_neg (not_le.mp hd), bias, bias, ite_eq_right hd, ite_eq_right hd]
    have := score_bound hq hqn b a (d := -d) (by omega) (by rw [← he]; simp)
    split_ifs at * <;> omega

variable [Fintype X]

theorem one (π : Equiv.Perm X) (a : X → ZMod n) (d : X → ℤ)
    (hπ : ∀ x, a (π x) = a x + d x) (hδ : ∀ x, d (π x) = d x)
    {q : ℕ} (hq : 0 < q) (hqn : q ≤ n)
    {r : ℝ} (hd : ∀ x, 3 * |(d x : ℝ)| ≤ r * q) :
    (card {x // low q (a x) + d x ≠ low q (a (π x))} : ℝ) ≤ r * card X := by
  let b x : ℝ := bias q (a x) (d x)
  have h x : ((if low q (a x) + d x ≠ low q (a (π x)) then 1 else 0) : ℝ) * q ≤
      r * q + b x - b (π x) := by
    refine le_trans ?_ (sub_le_sub_right (add_le_add_left (hd x) (b x)) (b (π x)))
    simp only [b, hδ, ne_eq, ite_not, ite_mul, zero_mul, one_mul]
    exact_mod_cast bias_bound hq hqn (a x) _ _ (hπ x).symm
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Equiv.sum_comp π b,
    Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_left_comm (card X : ℝ), ← mul_assoc] at hs
  rw [← Finset.sum_filter] at hs
  simpa [card_subtype] using
    le_of_mul_le_mul_right hs (by positivity)

/-- Vector version, budgeting `r` probability per bad coordinate.
The hypothesis `hP` lets one count exceptions to any property
that follows from no carries in any coordinate. -/
theorem many [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) (hqn : ∀ i, q i ≤ n)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * q i)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, low (q i) (a (π x) i) = low (q i) (a x i) + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X := by
  let Bad i := {x // low (q i) (a x i) + d x i ≠ low (q i) (a (π x) i)}
  have hb i : (card (Bad i) : ℝ) ≤ r * card X :=
    one π _ _ (fun x => hπ x i) (fun x => congrFun (hδ x) i)
      (hq i) (hqn i) (fun x => hd x i)
  have hs (x : {x // ¬ P x}) : ∃ y : Σ i, Bad i, y.2.val = x.val := by
    have ht := mt (hP x) x.property
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    exact ⟨⟨i, x, Ne.symm hi⟩, rfl⟩
  choose f hf using hs
  have hf' : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf, ← hf, he]
  refine (Nat.cast_le.mpr (card_le_of_injective f hf')).trans ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

/-- Standard digits without low part extraction. -/
theorem many_full [Fintype ι] (π : Equiv.Perm X) (a : X → ι → ZMod n) (d : X → ι → ℤ)
    (hπ : ∀ x i, a (π x) i = a x i + d x i) (hδ : ∀ x, d (π x) = d x)
    {r : ℝ} (hd : ∀ x i, 3 * |(d x i : ℝ)| ≤ r * n)
    {P : X → Prop} [DecidablePred P]
    (hP : ∀ x, (∀ i, ((a (π x) i).val : ℤ) = (a x i).val + d x i) → P x) :
    (card {x // ¬ P x} : ℝ) ≤ card ι * r * card X :=
  many π a d hπ hδ (fun _ => n) (fun _ => NeZero.pos _) (fun _ => le_rfl) hd
    (by simpa only [low_self])

end OAI.NumberTheory.Transcendence.Carry
