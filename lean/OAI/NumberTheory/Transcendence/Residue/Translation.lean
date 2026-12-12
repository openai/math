module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Crossings under translation of a residue class

Exact fraction crossing a face under a small signed translation.
Adapt Shared.Grid.Carry (bias, telescoping, one-edge); here full
residue and small displacement permit equality. Use Mathlib's
value-of-addition formulas (cf. PeriodRelations.PT.Cyclic).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Residue

namespace Translation

open Fintype

variable {N : ℕ} [NeZero N]

private theorem positive (x y : ZMod N) {u : ℤ}
    (u0 : 0 ≤ u) (uN : u < N)
    (xy : y = x + u) :
    (if (y.val : ℤ) = x.val + u then (0:ℤ) else N) = u + x.val - y.val := by
  have val : ((u : ZMod N).val : ℤ) = u := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt u0 uN]
  rw [xy]
  rcases lt_or_ge (x.val + (u : ZMod N).val) N with h|h
  · have := ZMod.val_add_of_lt h
    split <;> omega
  · have := ZMod.val_add_val_of_le h
    split <;> omega

private def score (x : ZMod N) (u : ℤ) : ℤ :=
  if 0 ≤ u then x.val else -(x.val : ℤ)

private theorem score_edge (x y : ZMod N) {u : ℤ}
    (hu : |u| < N) (xy : y = x + u) :
    (if (y.val : ℤ) = x.val + u then (0:ℤ) else N) =
      |u| + score x u - score y u := by
  by_cases h : 0 ≤ u
  · rw [score, score, ite_eq_left h, ite_eq_left h, abs_of_nonneg h]
    exact positive x y h (abs_lt.mp hu).2 xy
  · rw [abs_of_neg (not_le.mp h)] at *
    have := positive y x (by omega) hu (by rw [xy, Int.cast_neg, add_neg_cancel_right])
    rw [score, score, ite_eq_right h, ite_eq_right h]
    split_ifs at * <;> omega

/-- Exact face count. Maps X → residues needn't be injective. -/
theorem fraction {X : Type*} [Fintype X] {u : ℤ} (hu : |u| < N)
    (a : X → ZMod N) (π : Equiv.Perm X)
    (step : ∀ x, a (π x) = a x + u)
    {P : X → Prop} [DecidablePred P]
    (cross : ∀ x, P x ↔ ((a (π x)).val : ℤ) ≠ (a x).val + u) :
    (card {x // P x} : ℝ) = |(u:ℝ)| / N * card X := by
  let b x := score (a x) u
  have h : (∑ x, if P x then (N:ℤ) else 0) = ∑ x, (|u| + b x - b (π x)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [cross, ne_eq, ite_not]
    exact score_edge (a x) _ hu (step x)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp π b, Finset.sum_add_distrib, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← card_subtype] at h
  rw [mul_comm, ← mul_div_assoc, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact_mod_cast h

end Translation

end OAI.NumberTheory.Transcendence.Residue
