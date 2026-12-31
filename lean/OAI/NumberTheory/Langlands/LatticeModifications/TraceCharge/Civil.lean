module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FullToneAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-! # Civil bounty -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Wall AG AG.Space Lab
set_option autoImplicit false

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E] [WTProgram R]

variable {R} {S : Shape R} (A : Ordnance S)
    {σ : Type} [Finite σ] (d : Dial S σ)

/-- State laws at each auxiliary exponent, extending plaque calculations
from smooth classes to arbitrary states. -/
structure Civil : Prop where
  state i m e : WTProgram.State A d i m e
  tone {V : Venue (orthant σ)} {p : (A.alcove d).Bounty V} {T}
      (h : p.Pays T) (v : V.Staffed) (i m e) :
    FullTone i m e p
  through {V : Venue (orthant σ)} {p : (A.alcove d).Bounty V} {T}
      (h : p.Pays T) (v : V.Staffed) (i m e)
      (C : Canvas A.D) (α) :
    V.Through (ic 1) (p.wide i m e C α)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

