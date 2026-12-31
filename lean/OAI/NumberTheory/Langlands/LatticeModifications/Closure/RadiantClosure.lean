module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Citrus
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ShinesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SparkingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Incandescent

/-! # Radiance of citrus -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Filter Wall Reservoir
open scoped AG.Concrete Concrete

theorem radiant : ∀ᶠ r in wellspring.full, r.citrus.Radiant := by
  have := FieldSetup.Scope.Quake.voltageAPI
  filter_upwards [shines] with r h
  exact (h _ r.flowsInto_citrus).radiant (sparking r)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
