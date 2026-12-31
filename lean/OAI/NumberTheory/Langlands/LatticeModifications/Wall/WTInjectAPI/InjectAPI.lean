module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.InjectBound.Inject

/-!
# Chamber boundedness API
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space

class WTInjectAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)]
    [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [WTProgram R] : Prop where
  injectBound {S : Shape R} (A : Ordnance S) (hA : A.WTReady)
    {σ : Type} [Finite σ] (d : Dial S σ) (hd : d.Valid) (i : R.I) (j : ℕ)
    (e : (S.profile i).Aux → ℕ) :
    WTProgram.InjectBound A d i j e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
