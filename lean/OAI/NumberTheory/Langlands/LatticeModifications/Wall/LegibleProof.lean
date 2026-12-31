module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.ParcelStamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mix
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.ParcelStep

/-!
# Legibility laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint uBranch

variable (R : Roster) [ReelBase R] [ChowBM R.k] [Biv (Space R.k)]
  [TrayAPI R.p R.k R.n R.E]
  [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [FlatAPI R.k] [FlatCyclesAPI R.k] [ReelTrim R]
  [Transfer.Courier R.p R.k R.n R.E]
  [TransferLaw R.p R.k R.n R.E]
  [MarkerOrientationLaws R.p R.k R.n R.E] [JetOrientationLaws R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
  [ChernAPI R.k] [GrassChowAPI R.k] [Good (pt R.k)] [ChowPointAPI R.k]
  [ProjLineAPI R.k] [CycleRelAPI R.k]

lemma reelLegible (zar : ∀ S : Shape R, Zariski S.auxiliary) : ReelLegible R where
  legend_degree h := visible h
  legend_zero h := faint h
  recolor_mix h i := h.dyes_add i
  legend_step lo hi le i := Eon.Valid.parcel_step lo hi le i
  exists_letter lo i j hj := Eon.Valid.letter lo i j hj

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
