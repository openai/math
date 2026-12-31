module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Chest
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Awake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# The start of an annual program

Cab claims independent of any width bids, or even any track.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open PIT

variable {I : Type} {M : Machine I}

/-- Claims on unary chests and common bookkeeping, together
with enough for nonemptiness of postings. More elaborate staffings
than this (e.g. trying to enroll with office layouts) are users'
responsibility. -/
structure Cab.Start (r : Cab M P) (c : Census) : Prop where
  good : P.Good
  ci : r.U.CI
  awake : r.Awake
  wealth : Wealth M
  job : ∃ j : Job M, j.Valid r.U
  chest (H : Head P) : H.Good c → r.Chest H

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
