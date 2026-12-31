module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lantern
public import OAI.NumberTheory.Langlands.AG.Grass
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-!
Assembling the boulevard
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [GrassChowAPI R.k] [ChowModelAPI R.k]

lemma auxSlot_rep (j : S.Aux) : BRep (toPt (S.auxSlot j)) := by
  -- cf TrimStrong
  let X := ProjSpace (pt R.k) (S.auxIndex j)
  have b : BProper X.toPt := grass_proper (QC.free_fin_hasRank _ _).isBundle 1
  have := b.rep.source
  have := ChowModelAPI.zariski X
  exact (ChowModelAPI.proj_equiv R.p X).proper.rep.comp b.rep

variable [FlatBasic R.k] [R.Basis]

variable [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
variable [ChainOrientationLaws R.p R.k R.n R.E] [PanelSliceLaw R.p R.k R.n R.E]
variable [JetOrientationLaws R.p R.k R.n R.E] [JetDigitIso R.p R.k R.n R.E]
variable [JetDigitLaw R.p R.k R.n R.E] [AuxSliceLaw R] [TrimOrientLaws R]

lemma lookout_canvas (m : ℕ) (x : S.FullMat (baseAlg R.k)) :
    Canvas (S.trimOrient m) (S.skyOp m) (overlook x m) := by
  have : ∀ j, Good (S.auxSlot j) := fun j => (S.auxSlot_rep j).source
  have : ∀ j, Zariski (S.auxSlot j) := fun _ => ChowModelAPI.zariski _
  exact S.overlook_canvas m S.auxSlot_rep x

lemma boulevard [S.Tidy] : S.Boulevard where
  overlook x m _ := (S.lookout_canvas m x).openImm
  point m _ s hc hn := by
    obtain ⟨x,h⟩ := (S.perfectQP_trim m).exists_ratPt hc.isLocallyClosed hn
    exact ⟨x,⊥,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
