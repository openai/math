module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.OverDoors
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance

variable (R : Roster)
  [ReelBase R] [Subsingleton R.I]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

class OverHallAPI : Prop where
  hall {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {E : A.Edition σ} {H : A.Heat}
    (b : A.WTReady) (v : E.Valid) (hv : H.Valid) (s : E.Sends H)
    (D : Drape H.M) {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I) (k : 1 ≤ q.l)
    (le : A.floor ≤ q.l) (mi : H.min ≤ q.l) (bl : S.Bright q.l) :
    (overPost E H h i k Unit).Hall E.chart

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
