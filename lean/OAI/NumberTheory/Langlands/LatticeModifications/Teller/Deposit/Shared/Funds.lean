module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Telescope
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit

/-!
# Common funds across widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller


open PIT Wall

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v w : Viewer M} {P : Counter S s.F}

/-- Common reel covers both salaries. -/
structure Deposit.Shared (D : Deposit s v P) (E : Deposit s w P) (r : ℝ) : Prop where
  telescope : Office.Telescopes D.office E.office s P.ledger.heading r
  capital : ∃ reel, D.Capital reel ∧ E.Capital reel

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
