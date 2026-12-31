module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Polynomial trait for models

The local situation through the special fiber is described using the
affine line as parameter. Ramification replaces the parameter by a power;
in particular finitely many perfected tag polynomials can be made ordinary.
All models are isomorphic to their base over the complement of the origin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Polynomial

variable {R : Roster} {S : Shape R}

@[ext]
structure Trait (S : Shape R) where
  q : S.Panel → R.k[X]
  vanishes (j) : (q j).eval 0 = 0

namespace Trait

instance : Zero (Trait S) := ⟨⟨fun _ => 0, fun _ => eval_zero⟩⟩

@[simp] lemma q_zero (j) : (0 : Trait S).q j = 0 := rfl

/-- Evaluate tag data at a parameter. -/
def eval (T : Trait S) {A : Type} [CommSemiring A] [Algebra R.k A] (t : A) : S.Panel → A :=
  fun j => aeval t (T.q j)


variable (T : Trait S) {A B : Type} [CommSemiring A] [Algebra R.k A] (t : A)

lemma map_eval [CommSemiring B] [Algebra R.k B] (f : A →ₐ[R.k] B) (j) :
    f (T.eval t j) = T.eval (f t) j :=
  (aeval_algHom_apply ..).symm

@[simp] lemma eval_zero : T.eval (0 : A) = 0 := by
  funext j
  change (T.q j).eval₂ (algebraMap R.k A) 0 = 0
  rw [show (0 : A) = algebraMap R.k A 0 by simp, eval₂_at_apply, T.vanishes]

@[simp] lemma zero_eval : (0 : Trait S).eval t = 0 := funext fun _ => aeval_zero _

/-- Set the old parameter to the `m`th power of the new. -/
def pow (m : ℕ+) : Trait S where
  q j := (T.q j).comp (X ^ (m : ℕ))
  vanishes j := by
    rw [eval_comp, eval_pow, eval_X, zero_pow (show (m : ℕ) ≠ 0 from m.2.ne'), T.vanishes]

lemma eval_pow (m : ℕ+) :
    (T.pow m).eval t = T.eval (t ^ (m : ℕ)) := by
  funext j
  change aeval t ((T.q j).comp (X ^ (m : ℕ))) = _
  rw [aeval_comp, map_pow, aeval_X]
  rfl

end Trait

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
