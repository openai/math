module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Segre

import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.CohomologyClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Regular return: volume correction -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG

open scoped Concrete

public theorem volume_rule {k : Type} [Field k] {U : Space k} {m : ℕ} {F : Frame m U}
    (h : SegreZero F.Q m) : F.ReturnRule := by
  have := geometryLaw
  exact Frame.Rooted.rule (from_segre F.rk h)

public theorem facets {k : Type} [Field k] {U : Space k} {d}
    (h : Euler.ProperDim U d) : Facets U d := by
  exact facets_mod h

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
