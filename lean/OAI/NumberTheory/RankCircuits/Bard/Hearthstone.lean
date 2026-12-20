module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Loft
public import OAI.NumberTheory.RankCircuits.Tunnel.Kiln

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive)

open scoped Square.CastFees
local notation "ρ" => topS.res

theorem kiln_clearHarp : Kiln z.ClearHarp := by
  rw [show z.ClearHarp = fun x => z.house x = 0 from
    funext fun _ => propext clearHarp_house]
  apply z.house.kiln
  · exact fun _ h t => ((clearHarp_house.mpr h).smul t).house
  intro x h
  rw [← Loss.envelope_zero]
  refine le_antisymm (le_by_small 1 (fun t p q => ?_)) (Loss.nonneg ..)
  obtain ⟨y,a,b⟩ := h t p
  cash only [p,q,a,b,x.d_nonneg y,z.house.envelope_le x y,x.d_comm y]

end Archive
end OAI.NumberTheory.RankCircuits
