module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Availability
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExtensionSelection

/-! Direct use of Permit.councils, empty packet index type. Cf. Tail.Feeder. -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open HodgeBounds

theorem LimitSupply.of_prerequisites [FieldComparison.CentroidCosts] [VolumeComparison.PriceSelection.JointSelection] [RationalTests.Stock] :
    LimitSupply := by
  let L : Leaf Empty :=
    { D := ⊥
      P := Empty.elim
      δ := 1
      pos := one_pos
      mass := fun i => i.elim }
  exact ⟨L, _, Permit.councils (Ultrafilter.of_le _)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
