module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ends
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EndProof

import OAI.NumberTheory.Langlands.AG.GD.Bed.FloorEye
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! # Root selection closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall
variable {R : Roster}

public theorem endsAPI (S : Shape R) : EndsAPI S := by
  have := AG.chartDim R.k
  have := Shape.bedAPI_closed S
  have := Shape.canopyAPI_closed S
  constructor
  intro O _ X d c m
  obtain ⟨r,hi,mono,t⟩ := (X.special.bed c).rank m
  refine ⟨⟨d,r,hi,(@mono)⟩,rfl,Farm.Ladder.ends_of c t ?_⟩
  intro _ e
  exact (Shape.CanopyAPI.represents e).imp fun _ => Eq.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
