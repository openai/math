module

public import OAI.NumberTheory.Langlands.HilbRep.PI.Alternation
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Finite-rank Capelli identity and functoriality -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

variable {d : ℕ}

open Module

/-- An operator of rank at most k displays the compressed identity of order d > k².
No idempotence needed. -/
theorem finite {V : Type*} [AddCommGroup V] [Module ℂ V] (e : End ℂ V)
    {U : Submodule ℂ V} [Module.Finite ℂ U]
    (he : ∀ v, e v ∈ U) (hd : (finrank ℂ U)^2 < d)
    (x y : Fin d → End ℂ V) :
    capelli (fun j => e * x j * e) y = 0 := by
  let p := e.codRestrict U he
  let f : End ℂ U →ₗ[ℂ] End ℂ V :=
    (U.subtype.compRight ℂ).comp (p.lcomp ℂ _)
  let z (j) : U →ₗ[ℂ] U := p.comp ((x j).comp U.subtype)
  refine capelli_zero (x := f ∘ z) (fun h => ?_) y
  have hle := (LinearIndependent.of_comp f h).fintype_card_le_finrank
  exact hd.not_ge (by rw [sq, ← finrank_linearMap ℂ ℂ]; simpa using hle)

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  {r : A → B → Prop}

structure Closed (r : A → B → Prop) : Prop where
  one : r 1 1
  add {a b a' b'} : r a b → r a' b' → r (a + a') (b + b')
  smul {a b} (z : ℂ) : r a b → r (z • a) (z • b)
  mul {a b a' b'} : r a b → r a' b' → r (a * a') (b * b')

namespace Closed

theorem zero (h : Closed r) : r 0 0 := by simpa using h.smul 0 h.one

theorem sum (h : Closed r) {ι : Type*} {x : ι → A} {y : ι → B}
    (he : ∀ i, r (x i) (y i)) (t : Finset ι) :
    r (∑ i ∈ t, x i) (∑ i ∈ t, y i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using h.zero
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.add (he i) ih

theorem weave (h : Closed r) {x y : Fin d → A} {u v : Fin d → B}
    (hx : ∀ j, r (x j) (u j)) (hy : ∀ j, r (y j) (v j)) :
    r (weave x y) (weave u v) := by
  induction d with
  | zero => exact h.one
  | succ d ih =>
    rw [weave_succ,weave_succ]
    exact h.mul (hx _) (h.mul (hy _) (ih (fun _ => hx _) (fun _ => hy _)))

theorem capelli (h : Closed r) {x y : Fin d → A} {u v : Fin d → B}
    (hx : ∀ j, r (x j) (u j)) (hy : ∀ j, r (y j) (v j)) :
    r (capelli x y) (capelli u v) :=
  h.sum (fun _ => h.smul _ (h.weave (fun _ => hx _) hy)) _

end Closed

theorem closed_intertwine {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (p : A →ₐ[ℂ] End ℂ V) (q : B →ₐ[ℂ] End ℂ W) :
    Closed (fun a b => ∀ v, f (p a v) = q b (f v)) where
  one := by simp
  add h k := by simp [h,k]
  smul z h := by simp [h]
  mul h k := by simp [h,k]

end OAI.NumberTheory.Langlands.HilbRep.PI
