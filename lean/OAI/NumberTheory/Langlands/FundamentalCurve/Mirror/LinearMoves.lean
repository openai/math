module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.UFrame.Moves

/-! # Linearity passes to limits -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Space
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]

section

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)
    [∀ i, Space (C i)] [∀ i, Tensor (C i)] [P.full.UnitClosed] [P.full.MulClosed]
    [P.Monoidal] [∀ i, SpaceTensor (C i)]
    {D : J → Ac.{0}} [∀ j, Abel (D j)] (Q : ULPlan V D)
    [∀ j, Space (D j)] [∀ j, Tensor (D j)] [Q.full.UnitClosed] [Q.full.MulClosed]
    [Q.Monoidal] [∀ j, SpaceTensor (D j)]

theorem linear_into {A : Ac.{0}} [Space A] (F : ∀ i, AF A (C i)) (h)
    (hf : ∀ i, Linear (F i)) : Linear (P.into F h) := by
  intro a X
  rw [ULPlan.into_map, scalar_cat]
  exact congrArg (P.map _ _) (funext fun i => hf i a X)

theorem linear_send (F : ∀ j, AF P.Seq (D j)) (h) (hf : ∀ j, Linear (F j)) :
    Linear (P.send Q F h) := by
  intro a X
  rw [scalar_cat P, ULPlan.send_map, scalar_cat Q]
  exact congrArg (Q.map _ _) (funext fun j => hf j a (P.repr X))
end

theorem linear_rankedDiag (U : UFrame I) (C : Ac.{0}) [Abel C] [Tensor C]
    [Space C] [SpaceTensor C] [Measured C] [TensorMeasured C] :
    Linear (U.rankedDiag C) :=
  linear_into _ _ _ fun _ => linear_id

theorem linear_ranked (r : V.Reindex U) (C : I → Ac.{0}) [∀ i, Abel (C i)]
    [∀ i, Tensor (C i)] [∀ i, Space (C i)] [∀ i, SpaceTensor (C i)]
    [∀ i, Measured (C i)] [∀ i, TensorMeasured (C i)] :
    Linear (r.ranked C) :=
  linear_send _ _ _ _ fun _ => linear_eval _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
