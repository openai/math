module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
public import OAI.NumberTheory.Langlands.AG.GD.Pixel

/-!
# A closed domain over selected rows.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Farm.Crop

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}

/-- Domain gathering a set of rows. -/
def Gathers (C : M.Crop) (I : Finset C.ι) (s : M.special.gd.Pixel) : Prop :=
  ∀ x, x ∈ s.set ↔ ∃ i ∈ I, (C.row i).center ⤳ ptMap M.spIncl x

variable {C : M.Crop} {I : Finset C.ι} {s : M.special.gd.Pixel} (h : C.Gathers I s)

include h

lemma Gathers.pull_weak {L : EPicR M.special.gd}
    (hm : ∀ i ∈ I, Mild (C.row i) L) :
    EPicR.pull s.map L ∈ s.gd.weak := by
  apply GD.mem_weak_iff.mpr
  intro x
  obtain ⟨i,hi,hx⟩ := (h _).mp (s.mem x)
  exact GD.weakAt_pull s.map x (hm i hi _ hx)

end Farm.Crop
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
