module
-- OAI.NumberTheory.EllipticRank changes: same station as main.

public import OAI.NumberTheory.RankCircuits.VF.Setups
public import OAI.NumberTheory.RankCircuits.MW.Stage.Height
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] (z : Archive)

abbrev harpSQ := z.vf

/-- Here using topS. -/
abbrev harpFloor : Stage z.main where
  k := z.harpSQ
  s := hiSlot
  u := 1
  r := topS
  gaps := by trop
  good := by trop
  unit := by trop
  thin := by trop

/-- Same invoice; modified precision setting. -/
abbrev harpStage : Stage z.main :=
  { z.harpFloor with
    r := QS 1000002
    gaps := by trop
    thin := by
      change (hiSlot.ell ≺ₐ[_] 1) ∧ (1 / hiSlot.nu * hiSlot.self ≺ₐ[_] 1)
      trop }

variable [SQ.Passage]

/-- Has a representative with height at most zero through the stated precision. -/
def ClearHarp (X : z.Z.Pt) : Prop :=
  ∃ Y, z.Z.Projects Y X ∧
    (z.harpStage.height Y).val ≤ₐ[topS.v] 0

theorem harp_height (Y) : z.harpStage.height Y = z.harpFloor.height Y := rfl

theorem clearHarp_of_invoice {X : z.Z.Pt} {Y}
    (p : z.Z.Projects Y X)
    (h : (z.harpFloor.invoice Y).val ≤ₐ[topS.v] 0) : z.ClearHarp X := by
  obtain ⟨c,m,w⟩ := p.fits
  refine ⟨_,p,?_⟩
  rw [z.harp_height]
  have l := z.harpFloor.height_le w m
  rw [z.harpFloor.r_def] at l
  change _ ≤ₐ[z.main.G.res topS.v] _ at l
  rtrop only [h,l]

end Archive
end OAI.NumberTheory.RankCircuits
