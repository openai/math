module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSpan

/-!
# Gauge by terrain clocks
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- The Gauge's map from color widths to panel coordinates is by wall widths
using terrain clocks, linearly combined. -/
theorem gaugeWall (P : Pulp W) {g : Rise P.l Unit} (z : g.Tags) (G : Face) (x : G → ℝ)
    (j : (g.arr g.base ()).profile.Panel) :
    (P.gauge z G).width x ⟨(), j⟩ =
      (∑ i, x i • (g.arr g.base ()).wallWidth (S.clock.len (P.t.colors i))) j := by
  rw [gauge_width, panels_polar]
  change (g.arr g.base ()).wallWidth (S.clock.polar (fun i : G => P.t.colors i) x) j = _
  rw [ClockData.polar_eq_sum]
  simp only [map_sum, map_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
