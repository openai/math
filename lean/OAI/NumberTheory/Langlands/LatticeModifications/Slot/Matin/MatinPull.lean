module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Matin transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Cyc
variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]

variable {d : Diary p C} {V W : FB C} {y : ℤ → Sb (gen C W)}

theorem Matin.pull (h : Matin d y) (k : Mor V W) :
    Matin d (fun j => ((gen C).map k).pull (y j)) := by
  intro ε he
  obtain ⟨g, sharp⟩ := h ε he
  refine ⟨{g with f := (k ⊗ₐ aid g.Q) ≫ₐ g.f}, sharp.flat, ?_, sharp.jump⟩
  intro j
  change dist (((gen C).map (_ ≫ₐ _)).pull (g.union _))
    ((((gen C).map k).pull (y j)).tensor (⊤ : Sb (gen C g.Q))) ≤ _
  erw [Sb.tensor_top, (tRight_exact _).sub_pull, AF.map_seq,
    gen_tensor, AF.map_aid, Mor.seq_pull, ← Sb.tensor_top]
  exact (Mor.dist_pull_le _ _ _).trans (sharp.focused j)

theorem Matin.iso (h : Matin d y) (e : IsoA W V) :
    Matin d (fun j => ((gen C).map e.hom).push (y j)) := by
  convert h.pull e.inv using 1
  funext j
  exact ((gen C).iso e).push_eq_pull _

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
