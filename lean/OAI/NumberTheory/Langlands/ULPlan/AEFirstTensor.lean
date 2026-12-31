module

public import OAI.NumberTheory.Langlands.ULPlan.AEFirst
public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.TensorStrict

/-! # Two-stage interpretation with tensor -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

theorem aeZero_monoidal [∀ i, SemTensor (C i)] [P.full.MulClosed] :
    P.aeZero.Monoidal := by
  intro X Y Z s h
  rw [aeZero_weak] at h ⊢
  filter_upwards [h] with i hi
  exact (tLeft (P.eval i X)).map_isIso hi

variable [Serre.Available.{max u v}]

/-- The two stages strictly respect tensor (nonunital version). -/
theorem ae_semTensor [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal] :
    ∃ (_ : SemTensor P.aeQuo.cat) (F : STFun P.Seq P.aeQuo.cat) (G : STFun P.aeQuo.cat P.cat),
      F.toAF = P.aeQuo.F ∧ G.toAF = P.aeDrop ∧ F.Strict ∧ G.Strict := by
  let := P.aeQuo.semTensor P.aeZero_monoidal
  exact ⟨inferInstance, P.aeQuo.stFun P.aeZero_monoidal,
    P.aeQuo.descST P.aeZero_monoidal P.qST P.ae_inverts, rfl, rfl,
    fun _ _ => IsoA.isRefl_refl _, fun _ _ => IsoA.isRefl_refl _⟩

/-- The two stages strictly respect tensor. -/
theorem ae_tensor [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal] :
    ∃ (_ : Tensor P.aeQuo.cat) (F : TFun P.Seq P.aeQuo.cat) (G : TFun P.aeQuo.cat P.cat),
      F.toAF = P.aeQuo.F ∧ G.toAF = P.aeDrop ∧ F.Strict ∧ G.Strict := by
  let := P.aeQuo.tensor P.aeZero_monoidal
  exact ⟨inferInstance, P.aeQuo.tFun P.aeZero_monoidal,
    P.aeQuo.descT P.aeZero_monoidal P.qT P.ae_inverts, rfl, rfl,
    ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩,
    ⟨fun _ _ => IsoA.isRefl_refl _, IsoA.isRefl_refl _⟩⟩

end OAI.NumberTheory.Langlands.ULPlan
