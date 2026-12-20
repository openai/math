module
public import OAI.NumberTheory.RankCircuits.Square.Stamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Slot

instance : PartialOrder Slot where
  lt s t := ★(s ≤ t ∧ ¬ t ≤ s)
  lt_iff_le_not_ge s t := by
    standardize
    rfl
  le_refl s := by simp [le_def, HB.subset]
  le_trans := by
    simp only [le_def, HB.subset]
    intro s t u h g
    exact ⟨⟨g.1.1.trans h.1.1, h.1.2.trans g.1.2⟩, h.2.trans g.2⟩
  le_antisymm := by
    simp only [le_def, HB.subset]
    intro s t h g
    exact ext (HB.ext (g.1.1.antisymm h.1.1) (h.1.2.antisymm g.1.2)) (h.2.antisymm g.2)

end Slot
end OAI.NumberTheory.RankCircuits.Square
