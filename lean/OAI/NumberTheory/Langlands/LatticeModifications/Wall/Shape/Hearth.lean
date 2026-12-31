module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelBake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPerfect
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Finiteness hypotheses for shrine roofs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

namespace Shape
variable {R : Roster} (S : Shape R) [S.Tidy]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChowModelAPI R.k] [TrimOrientLaws R] [ChartedAPI R.k]
  [MarkProper R.p R.k R.n R.E]

lemma hearth : S.Hearth where
  home i a := by
    let B := bounded R.p R.k R.σ (S.profile i).word a
    have h : BProper B.toPt := MarkProper.proper ..
    have := h.rep.source
    have e : PerfectQP B := perfectQP_via_model R.p _
    exact e.prod S.perfectQP_aux
  uc i a := by
    let B := bounded R.p R.k R.σ (S.profile i).word a
    have h : BProper B.toPt := MarkProper.proper ..
    have := h.rep.source
    have := (TrimOrientLaws.aux S).rep.source
    exact ((TrimOrientLaws.aux S).uc.base (prod.isPullback B _).flip).comp h.uc

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
