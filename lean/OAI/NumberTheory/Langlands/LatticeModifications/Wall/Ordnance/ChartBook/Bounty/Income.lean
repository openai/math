module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic

/-!
# Income

A bounty on a chamber has income (measurement against a marked asset).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab AG WTProgram
variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ}

def income {V : Venue (orthant σ)} (p : (A.alcove d).Bounty V)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) :
    MarkCH A.D.wtRep (S.profile i).word →ₗ[ℂ] (V.C.Obj → ℂ) :=
  LinearMap.pi fun X => run A d i j e (p.stamp X)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
