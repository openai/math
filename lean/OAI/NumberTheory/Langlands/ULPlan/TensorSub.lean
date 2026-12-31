module

public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.ULPlan.SubPart

/-! # Tensor of raw subobjects -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal]

theorem sub_tensor (X Y : P.cat) (s : ∀ i, Sb (X.rep i)) (t : ∀ i, Sb (Y.rep i)) :
    P.sub (X ⊗ₒ Y) (fun i => (s i).tensor (t i)) =
      (P.sub X s).tensor (P.sub Y t) := by
  calc
    _ = (P.incl X s ⊗ₐ P.incl Y t).range := by
      rewrite [incl, incl, ← map_tensor, ← sub_range]
      rfl
    _ = _ := by
      rw [← subPartIso_hom_incl, ← subPartIso_hom_incl, tMap_seq]
      exact ((P.subPartIso X s).tensor (P.subPartIso Y t)).hom_epic.range_seq _

end OAI.NumberTheory.Langlands.ULPlan
