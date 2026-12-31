module

public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs
public import OAI.NumberTheory.Langlands.QuaternionicBasic

/-!
# Tensor weights

Paper 3 §10 (`def:weight`). We allow the target `Weight` to include
operators which do not commute with the quaternion action. The actual tensor
(and divisor) weights commute with it.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open scoped PTensor
open InnerProductSpace

/-- Weight space. -/
abbrev Weight (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Fin n → ℝ) × (PairIdx n → E →L[ℝ] E)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

section

variable {F : Type*} [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- Operator of a mixed tensor, before projecting (real spaces). -/
def crossOp : (E ⊗π[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  PTensor.lift (rankOne ℝ).flip

lemma crossOp_tmul (x : E) (y : F) : crossOp (x ⊗πₜ[ℝ] y) = rankOne ℝ y x := by
  rw [crossOp, PTensor.lift_tmul]
  rfl

end

variable [InnerProductSpace ℂ E] [CompleteSpace E] (Q : QuatStr E)

attribute [local instance] InnerProductSpace.complexToReal

/-- Projected operator of a mixed tensor. -/
@[expose] def crossProj : (E ⊗π[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  Q.proj ∘L crossOp

lemma crossProj_apply (x : E ⊗π[ℝ] E) : crossProj Q x = Q.proj (crossOp x) := rfl

lemma crossProj_tmul (x y : E) : crossProj Q (x ⊗πₜ[ℝ] y) = Q.proj (rankOne ℝ y x) := by
  rw [crossProj_apply, crossOp_tmul]

/-- Weight of a tensor on a power. -/
def wtT : Tens n E →L[ℝ] Weight n E :=
  (ContinuousLinearMap.pi fun i => PSquare.lift (innerSL ℝ) ∘L Tens.proj i).prod
    (ContinuousLinearMap.pi fun p => crossProj Q ∘L Tens.cross p.i p.j)

lemma wtT_fst (x : Tens n E) (i : Fin n) :
    (wtT Q x).1 i = PSquare.lift (innerSL ℝ) (Tens.proj i x) := by rfl

lemma wtT_snd (x : Tens n E) (p : PairIdx n) :
    (wtT Q x).2 p = crossProj Q (Tens.cross p.i p.j x) := by rfl

lemma wtT_commutes (x : Tens n E) (p : PairIdx n) :
    Q.Commutes ((wtT Q x).2 p) :=
  Q.commutes_proj _

lemma wtT_mul_fst (x y : Legs n E) (i : Fin n) :
    (wtT Q (PSquare.mul ℝ x y)).1 i = ⟪x i, y i⟫_ℝ := by
  rw [wtT_fst, Tens.proj_mul, PSquare.lift_mul]
  · rfl
  · exact fun a b => real_inner_comm b a

lemma wtT_mul_snd (x y : Legs n E) (p : PairIdx n) :
    (wtT Q (PSquare.mul ℝ x y)).2 p =
      Q.proj (rankOne ℝ (y p.j) (x p.i)) + Q.proj (rankOne ℝ (x p.j) (y p.i)) := by
  rw [wtT_snd, Tens.cross_mul, map_add, crossProj_tmul, crossProj_tmul]

end OAI.NumberTheory.Langlands.HeckeLFunctions
