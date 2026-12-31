module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Displacement
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Comparing scheduled units

`Schedule.relative`: colors relative to reference.
When their displacement tends to the shift by `r`,
the first ratio over the second tends to the volume of `r`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter Topology

variable {Leg : Type} {c : ClockData Leg}

/-- Schedule of given colors and constant reference. -/
abbrev Schedule.prefab (r : Leg → ℝ) (t : Col → c.Color) : Schedule c :=
  ⟨fun _ => false, t, fun _ => r, 0⟩

def Schedule.relative (s : Schedule c) (a : Col) : c.Color :=
  c.shift (-s.reference a.1) (s.color a)

variable [Fintype Leg]

namespace Schedule

lemma ratio_relative (s : Schedule c) (b : Badge) :
    s.ratio b = c.onsetProd (s.relative b.col) := by
  rw [relative, c.onsetProd_shift, ← zero_sub, c.vol_sub, c.vol_zero, one_div,
    div_inv_eq_mul, mul_comm]
  rfl

lemma ratio_compare (s t : Schedule c) (b : Badge) :
    s.ratio b / t.ratio b = (c.onsetProd (t.relative b.col - s.relative b.col))⁻¹ := by
  rw [c.onsetProd_sub, inv_div, ratio_relative, ratio_relative]

lemma ratio_compare_lim {I : Type*} {L : Filter I} {s t : I → Schedule c} {b : Badge} {r}
    (h : Tendsto (fun i => (t i).relative b.col - (s i).relative b.col) L (𝓝 (c.shift r 0))) :
    Tendsto (fun i => (s i).ratio b / (t i).ratio b) L (𝓝 (c.vol r)) := by
  simp_rw [ratio_compare]
  simpa [c.onsetProd_shift] using
    ((c.continuous_onsetProd.tendsto _).comp h).inv₀ (c.onsetProd_pos _).ne'

end Schedule
end OAI.NumberTheory.Langlands.LatticeModifications
