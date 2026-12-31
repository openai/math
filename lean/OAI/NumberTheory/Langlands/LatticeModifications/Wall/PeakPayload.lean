module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload
public import OAI.NumberTheory.Langlands.AG.Polish

/-!
# Fixed fibre for peak stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG AG.Space

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

/-- The fixed perfected weighted projective space, oriented by polishing
the flat orientation of the ordinary weighted projective space. -/
abbrev Fan.payload (f : Fan S) : Payload R.k where
  space := f.land
  dim := S.dim
  op := polishOp R.p f.wp.toPt

variable [ChartChow R.k] [Good (pt R.k)]

/-- Geometry of the peak payload. -/
class Shape.PeakPayloadAPI (S : Shape R) : Prop where
  valid (f : Fan S) : f.payload.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

