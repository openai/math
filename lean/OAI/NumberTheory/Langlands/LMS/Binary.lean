module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Binary cartesian product system

Equal-weight product of two systems, via aggregation over Bool.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u

variable {C : Ac} [Tensor C] [Rows C]

/-- Identification of `P` with a binary cartesian product. -/
structure Binary (S T P : LMS C) where
  pair {A} (x : S A) (y : T A) : P A
  onto {A} (z : P A) : ∃ x y, pair x y = z
  dist_sq {A} (x : S A) (y : T A) (x' : S A) (y' : T A) :
    dist (pair x y) (pair x' y') ^ 2 = (dist x x' ^ 2 + dist y y' ^ 2) / 2
  rk_pair {A} (x : S A) (y : T A) : rk (pair x y) = (rk x + rk y) / 2
  zero (A) : (0 : P A) = pair 0 0
  shift_pair {A} (x : S A) (y : T A) (t : ℝ) :
    shift (pair x y) t = pair (shift x t) (shift y t)
  act_pair {A B} (e : Row.Iso A B) (x : S A) (y : T A) :
    P.act e (pair x y) = pair (S.act e x) (T.act e y)
  sum_pair {A B} (h : Row.Same A B) (x : S A) (y : T A) (x' : S B) (y' : T B) :
    P.sum h (pair x y) (pair x' y') = pair (S.sum h x x') (T.sum h y y')
  mul_pair {A B} (x : S A) (y : T A) (x' : S B) (y' : T B) :
    P.mul (pair x y) (pair x' y') = pair (S.mul x x') (T.mul y y')
  sup_pair {A} (x : S A) (y : T A) (x' : S A) (y' : T A) :
    pair x y ⊔ pair x' y' = pair (x ⊔ x') (y ⊔ y')
  inf_pair {A} (x : S A) (y : T A) (x' : S A) (y' : T A) :
    pair x y ⊓ pair x' y' = pair (x ⊓ x') (y ⊓ y')
  interp_pair {A} (x : S A) (y : T A) (x' : S A) (y' : T A) (t : ℝ) :
    interp (pair x y) (pair x' y') t = pair (interp x x' t) (interp y y' t)

class HaveBinary : Prop where
  exists_binary {C : Ac.{u}} [Tensor C] [Rows C] (S T : LMS C) :
    ∃ P : LMS C, Nonempty (Binary S T P)

export HaveBinary (exists_binary)

namespace Binary

variable {S T P : LMS C} (p : Binary S T P) {A : Row C}

lemma eq_iff (x : S A) (y : T A) (x' : S A) (y' : T A) :
    p.pair x y = p.pair x' y' ↔ x = x' ∧ y = y' := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, p.dist_sq, div_eq_zero_iff]
  simp [(add_eq_zero_iff_of_nonneg (sq_nonneg (dist x x')) (sq_nonneg (dist y y')))]

lemma le_iff (x : S A) (y : T A) (x' : S A) (y' : T A) :
    p.pair x y ≤ p.pair x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [← sup_eq_right, p.sup_pair, p.eq_iff, sup_eq_right, sup_eq_right]

lemma dist_zero_sq (x : S A) (y : T A) :
    dist (p.pair x y) 0 ^ 2 = (dist x 0 ^ 2 + dist y 0 ^ 2) / 2 := by
  rw [p.zero A, p.dist_sq]

lemma pairing_pair (x : S A) (y : T A) (x' : S A) (y' : T A) :
    pairing (p.pair x y) (p.pair x' y') = (pairing x x' + pairing y y') / 2 := by
  unfold pairing
  rw [p.dist_sq, p.dist_zero_sq, p.dist_zero_sq]
  ring

lemma gap_pair (x : S A) (y : T A) (x' : S A) (y' : T A) :
    gap (p.pair x y) (p.pair x' y') = (gap x x' + gap y y') / 2 := by
  unfold gap
  rw [p.inf_pair, p.rk_pair, p.rk_pair]
  ring

end Binary

end OAI.NumberTheory.Langlands.LMS
