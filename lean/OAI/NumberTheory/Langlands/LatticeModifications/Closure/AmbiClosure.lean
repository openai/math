module

public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Ambi
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ShinesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SparkingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.AmbiTune
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Model

/-! # Two-handed luminance -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Filter Wall Reservoir
open scoped AG.Concrete Concrete

attribute [local instance] Sampling.rippleAPI

theorem ambi : ∀ᶠ r in wellspring.full, r.citrus.Ambi := by
  have := FieldSetup.Scope.Quake.voltageAPI
  filter_upwards [shines] with r h
  refine (h _ r.flowsInto_citrus).ambi (sparking r) ?_
  intro F _ _ S p l B _ _ g D k z _ fit u X leg
  exact Crown.flips _ _ Exchange.modelKit.solve fit X
    (shown (D.stamp.active g g.base D.floor z fit) X)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
