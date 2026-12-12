module

import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Existence
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPullback
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Frame

/-! # ChernClasses -/

public section

theorem OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws.assembled :
    OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.Picard.ChernLaws.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

theorem OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPull.assembled :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPull :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPull.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)

theorem OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Covered.assembled :
    OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Covered :=
  @OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.Covered.assemblyStep
    (@OAI.NumberTheory.Transcendence.BettiExcision.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.Refine.SmoothAffineResolution.assembled)
    (@OAI.NumberTheory.Transcendence.WeakLefschetz.Boundary.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton.ThinPull.assembled)
