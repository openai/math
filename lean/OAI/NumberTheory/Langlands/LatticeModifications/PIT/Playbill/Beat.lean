module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.AuxPair

/-!
# Universal auxiliary torsion drum form
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT.Playbill

open Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {B : Playbill M D ι}


variable (B)

/-- Operational station criterion for even *torsion* auxiliary support.

Width is the `τ` of v's (wide) lamp. Quantifies over all admissible auxiliary
submodules in this convention: give width-level auxiliary as the image modulo
the width-depth image of any supported active auxiliary matrix. -/
structure Beat (v : Viewer M) (L : Lab ι) : Prop where
  -- Waltzes in station, display, expansions
  chime : B.studio.Chime L
  -- Thus torsion image in these venues:
  -- a. periodic presentation at edge level available
  sliver (x : B.seeds.Obj) (h : B.EndAux x)
    (s : ∀ᶠ i in B.edict.st.U.f, (M.bench i).s.Supports (B.grove.hedge.region i) (h i)) :
    ∃ f g : B.Auxiliary x, f.Partners v g ∧
      ∀ᶠ i in B.edict.st.U.f,
        ((v.lamp i).eye.map (f.f i)).range =
          ((v.lamp i).eye.map (h i)).range ⊔ (v.lamp i).deep _
  -- b. every such presentation is a Drum
  player {x} {f g : B.Auxiliary x} : f.Partners v g → B.studio.Drum f.edge g.edge

end PIT.Playbill
end OAI.NumberTheory.Langlands.LatticeModifications
