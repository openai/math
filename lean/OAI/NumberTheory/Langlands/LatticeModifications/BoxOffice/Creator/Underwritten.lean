module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Caps
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Ceiling
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Salary

/-!
# Underwriting

This criterion lets an Era caller fix a donor’s billing bound before
selecting any paid photo or invoice. Enough to use uniform donors if
profiles and tariff are fixed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Creator
open Wall AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E]
    [WTProgram R]

def Underwritten (f : Creator S) (A : Ordnance S) : Prop :=
  ∀ ⦃σ : Type⦄ [Finite σ] ⦃d : Dial S σ⦄ ⦃M : ℝ⦄, d.Valid → d.Basis M →
    ∀ ⦃V : Venue (orthant σ)⦄ ⦃B : (A.alcove d).Bounty V⦄ ⦃T⦄,
      V.Staffed → B.Pays T →
      V.Caps f.j (Fabric.ceiling S.profile T M) (f.salary B)

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Creator
