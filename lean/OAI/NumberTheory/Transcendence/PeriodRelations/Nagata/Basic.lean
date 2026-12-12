module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Compactification

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations

open AlgebraicGeometry

/-- Nagata compactification over an affine base. Optional
`open scoped OAI.NumberTheory.Transcendence.PeriodRelations.Nagata` for instance. -/
class Nagata : Prop where
  compactifiable {S : Scheme.{0}} [IsAffine S] (X : SFT S) : X.Compactifiable

namespace Nagata

attribute [scoped instance low] compactifiable

end Nagata

end OAI.NumberTheory.Transcendence.PeriodRelations
