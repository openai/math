module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop

/-! # Stronger locality of row masses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop

open AG

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O} (C : Crop M)

/-- More local intersection properties. -/
structure Detailed : Prop extends C.Honest where
  /-- The first argument needs to be nonnegative only at the center. -/
  local_first {L ls i} :
    (∀ x, Space.ptMap M.spIncl x = (C.row i).center → L ∈ M.special.gd.weakAt x) →
    (∀ L ∈ ls, Mild (C.row i) L) → 0 ≤ C.mass (L::ls) i
  /-- Vanishing on a list of effective rational vertical arguments with
  no common support meeting the closure of the center. -/
  vertical {ds : List (VDivR M.param)} (h : ∀ d ∈ ds, VDivR.Eff d) (i : C.ι)
      (he : ∀ x, (C.row i).center ⤳ x → ∃ d ∈ ds, x ∉ VDivR.supp d)
      (ls) : C.mass (ds.map M.cl ++ ls) i = 0

variable {C}

lemma Detailed.scale (h : C.Detailed) {s : ℝ} (hs : 0 ≤ s) :
    (C.scale s).Detailed where
  toHonest := h.toHonest.scale hs
  local_first e f := mul_nonneg hs (h.local_first e f)
  vertical f i he ls := by rw [scale_mass, h.vertical f i he, mul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop
