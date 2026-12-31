module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-! # Constant payload geometry -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster}

structure Parcel (X : Space R.k) (d : ℕ) : Prop where
  pqp : PerfectQP X
  proper : PQPProper (toPt X)
  pure : PureDim X d
  normal : NormalP X

def Towel {S : Shape R} {X : Space R.k}
    (P : (S.gd 1).Action (prod.fst (Y := X))) : Prop :=
  ∃ L : QC.Line X, RelAmple (toPt X) L ∧ ∃ M : ELine P.gd, M.val = L.pull prod.snd

class ParcelAPI (S : Shape R) : Prop where
  sail (pos : ∀ i, 0 < S.panelDim i) : Parcel S.sailSpace S.sailDim
  yacht (pos : ∀ i, 0 < S.panelDim i) (f : Fan S) : Parcel f.yacht S.dim
  towel (pos : ∀ i, 0 < S.panelDim i) {f : Fan S} (w : f.Wrap) :
    Towel w.wind ∧ Towel w.hull

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
