module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Temperate
import OAI.NumberTheory.Langlands.LatticeModifications.Ripple
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.GeyserClosure

/-! Uniform rate over roots (in each scope and shape). -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem sunbeam [DayKit] :
    ∀ᶠ t in daytime, ∃ D ≥ t.d, D.Beaming t.c ∧ D.Uniform := by
  rw [eventually_iff]
  filter_upwards [Closure.geyser] with r f F _ _ S W _ hd
  obtain ⟨D,h,b⟩ := Ripple.beam hd.ne' (f _ r.flowsInto_citrus)
  filter_upwards [eventually_le_atBot D] with d e using ⟨D,e,b,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
