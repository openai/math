module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Exchange

/-!
# Principalization at fixed layer
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

class PrincipalizeLaw (S : Shape R) : Prop where
  ideal {O : Layer S} {T} {X : Model O T} (o : O.Valid) (x : X.farm.job.Clean)
    {I} (w : Weed X.farm.job I) (i : X.gd.KeepsIdeal I) :
    ∃ Y : Model O T, ∃ a : Y.Hoist X, a.Noble ∧
      (I.pull a.map).Principal ∧ ∃ D, Prize a.farmMap I D
  fee {O : Layer S} {T} {X : Model O T} (o : O.Valid) (x : X.farm.job.Clean)
    {d e : VDivR X.farm.param}
    (hd : RealCoeff.Rational d) (he : RealCoeff.Rational e) :
    ∃ Y : Model O T, ∃ a : Y.Hoist X, a.Noble ∧
      ∃ c : VDivR Y.farm.param, RealCoeff.Rational c ∧
        ∀ y : Y.farm.param.Touch, y.eval c =
          min (y.eval (a.farmMap.transplant.fee d))
            (y.eval (a.farmMap.transplant.fee e))

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
