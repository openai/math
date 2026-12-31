module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

/-!
# Selected sales

Varying the measure used to value the crops. The marginals on
leg plaques are required to be the nominal volumes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

def Wall.Setting.legVol {R : Roster} (D : Setting R) (U : Set D.Stone) :=
  D.plaques.μ (D.etch ⁻¹' U)

namespace Summit

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)} (σ : Summit t Ω)

structure Alloy (ν : σ.A.D.Trace) : Prop extends σ.A.D.Average ν where
  leg (b : Bool) (U) : IsClopen U →
    ν.amount ((σ.view b).project ⁻¹' U) = (l.setting Unit).legVol U

def Selected (u : σ.O.Sale) : Prop := ∃ ν, σ.Alloy ν ∧ σ.sale ν = u

end Summit
end OAI.NumberTheory.Langlands.LatticeModifications
