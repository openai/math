module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.CellCover
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.ChernClasses
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Existence

/-! # MarkedCovers -/

public section

namespace OAI.NumberTheory.Transcendence

theorem PeriodRelations.Marked.FullCover.holds :
    PeriodRelations.Marked.FullCover :=
  @PeriodRelations.Marked.FullCover.assemblyStep
    (@PeriodRelations.FinitePlaces.Skeleton.Covered.assembled)

end OAI.NumberTheory.Transcendence
