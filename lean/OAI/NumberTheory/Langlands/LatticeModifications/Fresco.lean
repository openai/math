module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed

/-!
# Wages determined by split wages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab DG Denouement

namespace Lab.Venue

/-- Closedness for pointwise convergence subject to a uniform mass bound. -/
def FundClosed {ι : Type} {L : Lab ι} (V : L.Venue) (F : Submodule ℂ (V.C.Obj → ℂ)) : Prop :=
  ∀ z ∈ L.tube, ∀ k, IsClosed {q | q ∈ F ∧ V.Funds z k q}

end Lab.Venue

namespace Wall.Ordnance.ChartBook.Bounty

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {V : Venue (orthant σ)} {b : A.ChartBook σ}

/-- All split wages lie in F. -/
def Glow (p : b.Bounty V) (F : Submodule ℂ (V.C.Obj → ℂ)) : Prop :=
  ∀ ⦃x⦄, b.shelf.Active x →
    ∀ ⦃s⦄, (b.q x).dir.Eligible s → Split (b.q x).dir.desk s →
      p.wage x s ∈ F

/-- The proposed wage belongs to the span of the split wages, up to limits under
uniform funding. The assertion is conditional on the bounty being genuine. -/
def Fresco (p : b.Bounty V) (f : V.C.Obj → ℂ) : Prop :=
  V.Staffed → ∀ ⦃T⦄, p.Pays T →
    ∀ F, V.FundClosed F → p.Glow F → f ∈ F

end Wall.Ordnance.ChartBook.Bounty
end OAI.NumberTheory.Langlands.LatticeModifications
