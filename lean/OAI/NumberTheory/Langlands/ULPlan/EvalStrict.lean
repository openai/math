module

public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.TensorStrict

/-!
# The canonical strict functors in a measured ultralimit

Summary checks that the tensor instances precisely extend via
evaluation at the sequence stage, then descend via the quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

theorem canonicalTensor_nonunital
    [∀ i, SemTensor (C i)] [P.full.MulClosed]
    [Serre.Available.{max u v}] [P.Monoidal] :
    (∀ i, (P.evalST i).toAF = P.eval i ∧ (P.evalST i).Strict) ∧
    (P.qST.toAF = P.q ∧ P.qST.Strict) :=
  ⟨fun _ => ⟨rfl, fun _ _ => IsoA.isRefl_refl _⟩, rfl, fun _ _ => IsoA.isRefl_refl _⟩

theorem canonicalTensor
    [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed]
    [Serre.Available.{max u v}] [P.Monoidal] :
    (∀ i, (P.evalT i).toAF = P.eval i ∧ (P.evalT i).Strict) ∧
    (P.qT.toAF = P.q ∧ P.qT.Strict) :=
  ⟨fun _ => ⟨rfl, ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩⟩,
    rfl, ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩⟩

end OAI.NumberTheory.Langlands.ULPlan
