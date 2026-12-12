module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open Filter

/-- Tick thermal scalar, cloud freely over positive integer B.
Bottom temperature and ultrafilter arbitrary.
Side arbitrary in this raw syntax. -/
structure GateScale (x : ℝ) where
  pod : FourierGates.Pod ℕ
  free : (pod.b.U : Filter ℕ) ≤ atTop
  step : pod.b.step = VolumeComparison.tick
  tick : pod.b.t = VolumeComparison.tick
  large : 2 ≤ x
  J : Type
  bottom : Ultrafilter J
  depth : J → ℝ
  colder : Tendsto depth bottom atTop

variable {x : ℝ}

@[implicit_reducible] def GateScale.fuel (c : GateScale x) : ThermalInput where
  ι := ℕ
  b := c.pod.b
  side := c.pod.s
  price := c.pod.p
  B := Nat.succ
  b_pos := Nat.succ_pos
  step := congrFun c.step
  k := x
  k_one := le_trans (by norm_num) c.large
  J := c.J
  u := c.bottom
  M := c.depth
  tendsto := c.colder
  lower := ⟨1, by rw [c.step,c.tick]; simp⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
