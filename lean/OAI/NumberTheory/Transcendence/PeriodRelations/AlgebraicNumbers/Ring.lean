module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Tactic.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Polytime ring operations

`RingOps K`: ordinary operations including equality, binary integer cast
and powers (unary exponent). `GoodRing K`: also compact codes, long sums
and products, determinants. `FieldOps` and `GoodField`: also inverse.

The stronger assumptions aren't automatic: even if binary addition is easy,
a running sum could blow up in size (e.g. sums of varying square roots
with explicit minpoly encodings).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polytime

@[pt_atom] def RingOps (K : Type*) [Ring K] [PRep K] :=
  EqP K ∧ₚ
  (INPUTP a : ℤ, Get (a : K)) ∧ₚ
  (INPUTP a b : K, Get (a+b)) ∧ₚ
  (INPUTP a : K, Get (-a)) ∧ₚ
  (INPUTP a b : K, Get (a*b)) ∧ₚ
  (INPUTP (a : K) (n : ℕ), Get (a^n))

@[pt_atom] def GoodRing (K : Type*) [CommRing K] [PRep K] :=
  RingOps K ∧ₚ
  CompactP K ∧ₚ
  (INPUTP l : List K, Get l.sum) ∧ₚ
  (INPUTP l : List K, Get l.prod) ∧ₚ
  (INPUTP (n : ℕ) (M : Matrix (Fin n) (Fin n) K), Get M.det)

@[pt_atom] def FieldOps (K : Type*) [Field K] [PRep K] :=
  RingOps K ∧ₚ (INPUTP a : K, Get a⁻¹)

@[pt_atom] def GoodField (K : Type*) [Field K] [PRep K] :=
  GoodRing K ∧ₚ (INPUTP a : K, Get a⁻¹)

/-!
The bundle tasks are atomic for `pt` (unfold them to construct manually).
The following lemmas expose the components to `pt`; e.g., it can obtain
addition in K by inferring `RingOps K` by inferring `FieldOps K`.
-/

@[pt_rule 10]
theorem ringOps_pt : CanPT (ALLP (K : Type*) [Ring K] [PRep K], RingOps K ⟶ₚ
    (EqP K ∧ₚ
    (INPUTP a : ℤ, Get (a : K)) ∧ₚ
    (INPUTP a b : K, Get (a+b)) ∧ₚ
    (INPUTP a : K, Get (-a)) ∧ₚ
    (INPUTP a b : K, Get (a*b)) ∧ₚ
    (INPUTP (a : K) (n : ℕ), Get (a^n)))) := by unfold RingOps; pt

@[pt_rule 10]
theorem goodRing_pt : CanPT (ALLP (K : Type*) [CommRing K] [PRep K], GoodRing K ⟶ₚ
    (RingOps K ∧ₚ
    CompactP K ∧ₚ
    (INPUTP l : List K, Get l.sum) ∧ₚ
    (INPUTP l : List K, Get l.prod) ∧ₚ
    (INPUTP (n : ℕ) (M : Matrix (Fin n) (Fin n) K), Get M.det))) := by unfold GoodRing; pt

@[pt_rule 20]
theorem fieldOps_pt : CanPT (ALLP (K : Type*) [Field K] [PRep K], FieldOps K ⟶ₚ
    (RingOps K ∧ₚ (INPUTP a : K, Get a⁻¹))) := by unfold FieldOps; pt

@[pt_rule 10]
theorem goodField_pt : CanPT (ALLP (K : Type*) [Field K] [PRep K], GoodField K ⟶ₚ
    (GoodRing K ∧ₚ FieldOps K)) := by unfold GoodField FieldOps; pt

example : CanPT (ALLP (K : Type*) [Field K] [PRep K], GoodField K ⟶ₚ
    INPUTP a b : K, Get (-(a⁻¹ * (b+a)))) := by pt

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
