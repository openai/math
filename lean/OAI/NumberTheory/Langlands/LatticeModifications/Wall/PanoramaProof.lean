module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Impress
import OAI.NumberTheory.Langlands.LatticeModifications.Corr.TransposeCross

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory
open AG Space

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
  [Crossing R.p R.k R.n R.E]
  [ChartChow R.k] [ChartChowAPI R.k]
  [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k]
  [ChartedAPI R.k] [EulerOnAPI R.k] [EulerAPI R.k] [ChernAPI R.k]
  [PairProper R.p R.k R.n R.E] [CrossGap R.p R.k R.n R.E]
  [CorrMatrix R.p R.k R.n R.E] [CrossingLaws R.p R.k R.n R.E]
  [CorrMatrixLaws R.p R.k R.n R.E]
  [JetOrientationLaws R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [MarkerOrientationLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
  [MarkerSweepLaw R.p R.k R.n R.E] [SmokeAPI R]

lemma panoramic : PanoramaAPI R where
  panorama w s z h := by
    have print := z.print_paint w s h
    have := w.reflux.base.good
    constructor
    · exact print
    · exact ⟨_,print,fun _ hc => Shape.Rattle.Hot.Print.unique z hc print⟩
    intro c hc a t r r' x y
    rw [hc.unique z print]
    rw [← (bounded.pd_gradedIso r).bijective.injective.eq_iff]
    have eq : z.reverseCross = Corr.transpose
        (Corr.left z.a.pre (Corr.right z.a.post (Corr.bare R.p R.k z.a.x z.a.y))) :=
        (Corr.transpose_cross z.a.pre z.a.post z.a.rx z.a.ry).symm
    rw [eq, MarkerSweepLaw.sweep r r']

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
