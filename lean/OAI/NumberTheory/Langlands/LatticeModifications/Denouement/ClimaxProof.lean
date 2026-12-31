module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.ClimaxLaw.Climax
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.SpanLaw.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Tripwire

/-!
# Finale
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open Calibration Kneeboard

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [SealLaw] [Price.InitialAPI] [CurtainLaw N]
    [LocalAPI N] [SwayAPI N] [RecessLaw] [SpanLaw]

theorem ignition : Ignition N where
  fuse patron letter ok split :=
    letter.fuse patron.carnival.toFestive (letter.wired patron) SpanLaw.sways ok split

theorem climaxLaw [BookLaw] [DepositLaw] [AngleLaw] [LetterLaw]
    [Ocarina.PaidLaw N] : ClimaxLaw N where
  wages fit sings fair _ ok split := by
    have : Ignition N := ignition
    obtain ⟨_,patron⟩ := Ocarina.PaidLaw.patron sings fit .full
    exact salary fair fit patron ok split

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
