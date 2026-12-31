module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ParkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.VisibilityClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Relay

/-! # Coverage closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall Filter
open scoped AG.Concrete Concrete

public theorem broadcasts :
    ∀ᶠ r in Reservoir.wellspring.full, ∀ c, FlowsInto r c →
      ∀ {F : Type} [Field F] [NumberField F] (S : FieldSetup F),
        (Iris.broadcast S c).Coverage := by
  have := Iris.hasAdvance
  have := haveLocale
  filter_upwards [blooming] with r h c f
  intro F _ _ S
  exact Iris.coverage (Iris.relay f) h S

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
