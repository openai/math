module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectScale

/-!
# Cropping the patch on the amplified wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open Pair

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {X Y W : C}

def Promising (x : Sb (X ⊗ₒ Y)) (ε : ℝ) : Prop :=
  ∃ (W : C) (lo hi : Sb W), lo ≤ hi ∧ rk lo < rk hi ∧
    RectNear ((tAssoc X Y W).hom.push (scrap lo hi x)) (ε * (rk hi - rk lo))

theorem Promising.crop [AllLengths C] {x : Sb (X ⊗ₒ Y)} {ε} (h : Promising x ε) :
    RectApprox x ε := by
  obtain ⟨W,a,b,le,pos,near⟩ := h
  obtain ⟨H,Q,i,j,mass,recov⟩ := harvest a b le x
  apply (RectApprox.right_iff (D := Q) (mass.symm ▸ sub_pos.mpr pos)).mp
  rw [padR, ← recov, mass,mul_comm (rk b - rk a)]
  rw [← tMap_aid X Y, ← Mor.seq_push, tAssoc_nat, Mor.seq_push]
  apply RectApprox.push
  have eq :
      (tAssoc X Y H).hom.push (((aid X ⊗ₐ aid Y) ⊗ₐ i).pull (scrap a b x)) =
      (aid X ⊗ₐ (aid Y ⊗ₐ i)).pull ((tAssoc X Y W).hom.push (scrap a b x)) := by
    apply (tAssoc X Y H).hom_epic.pull_injective
    rw [(tAssoc ..).hom_monic.pull_push, ← Mor.seq_pull, ← tAssoc_nat,
      Mor.seq_pull, (tAssoc ..).hom_monic.pull_push]
  rw [eq]
  exact (RectApprox.of_near near).pull _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
