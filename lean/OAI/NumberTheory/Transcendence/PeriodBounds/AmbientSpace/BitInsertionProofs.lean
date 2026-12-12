module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BitInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FoldBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Separate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Wrong
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.Separate
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldAmbient
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldBitInsertion
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldCapsLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.GradeBaseLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.SeparateLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldCapsLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.BitInsertionLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.FoldBaseFacts.holds)
