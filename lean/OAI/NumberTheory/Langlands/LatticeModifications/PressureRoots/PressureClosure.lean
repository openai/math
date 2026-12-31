module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Headlines
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SessionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.EditionPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ReleaseClosure

/-!
# Pressure

Any headliner gives the pressure results, on its own
physical Lab (`Headlines`), with the indicated playback
qualification (`Backstage`).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open ArithmeticIntersections Arith
open scoped AG.Concrete Concrete

variable [DayKit] {B : Base} [B.Valid] [SlopeTensor B.R]
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B P R}

public theorem pressure (h : f.Headliner) :
    Headlines f ∧ Backstage f := by
  refine printing Closure.release h ?_ ?_
  · intro F _ _ S
    exact sessions h S
  · have := haveTrajectory
    intro F _ _ S p _ l y I U r A g hr
    exact ⟨Duration.bridge h hr, Duration.tautPlayback h g hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
