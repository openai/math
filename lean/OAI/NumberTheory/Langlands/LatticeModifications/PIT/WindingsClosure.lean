module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Drawing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Splice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RowInk

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive

/-!
# Closure: horizontal windings

Imports PIT closure.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

private theorem keyCrosswind : Crosswind := by
  exact crosswind

attribute [local instance] keyCrosswind

theorem towKit : TowKit := by
  apply towKit_of
  intro I M s p h Y g
  exact h.toFoundation.vacant

attribute [local instance] towKit

theorem drawTrace : Kite.Draw.Trace := by
  exact Kite.Draw.has_trace

attribute [local instance] drawTrace spliceKit

theorem sail_dynamic : ∃ f, NorthWind.Works f ∧ f.Wide ∧ f.Dynamic := by
  have h : Kite.Draw.mill.Dynamic := Kite.Draw.dynamic
  exact ⟨_,h.works,h.wide,h⟩

theorem sail_forth : ∃ f, NorthWind.Works f ∧ f.Wide := by
  obtain ⟨_,w,d,_⟩ := sail_dynamic
  exact ⟨_,w,d⟩

theorem haulReady : Haul.Ready := by
  exact Kite.Draw.dynamic.ready

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
