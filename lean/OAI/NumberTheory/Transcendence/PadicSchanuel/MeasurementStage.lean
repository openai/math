module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Measurement
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Pattern

/-!
# Parameters for flag measurements

Fix a state-space model with its archimedean flag measurement, selected scales,
degree cutoff, and bandwidth. Adapted from the complex Schanuel measurement
system in `Schanuel.Specialization.MeasurementSystem`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

namespace CalibrationProblem
variable (j : CalibrationProblem p)

/-- Induced scale. Same as `j.d.clock.along f.n f.tendsto`, using
`plan.K` for good reduction behavior with the StateSpace and ThermalSystem APIs. -/
abbrev zoom (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) : GrowthScale f.I where
  U := f.V
  k i := j.plan.K (f.n i)
  k_large _ := j.plan.two_le_K _
  grows := f.K_grows
  a := j.d.a
  a_pos := j.d.a_pos
  a_lt := j.d.a_lt

abbrev ramp (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) : MovingFlags.LogScale f.V :=
  ⟨(j.zoom f).k, (j.zoom f).grows⟩

abbrev special (f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan) (s : ℝ) (hs : s ∈ j.d.clock.interval) :
    MovingFlags.LogScale f.V where
  height i := (j.waist s hs).S (f.n i)
  grows := (j.waist s hs).S_grows.comp f.tendsto

end CalibrationProblem

variable [StateSpace.Facts]

/-- The archimedean stage: has a measurement device at the given depth. -/
structure MeasurementStage (j : CalibrationProblem p) where
  f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan
  A : f.I → StateSpace
  /-- Depth exponent. -/
  s : ℝ
  s_mem : s ∈ j.d.clock.interval
  /-- Maximum profile weight/degree. -/
  N : ℕ
  /-- Measurement radius (times the tick gives the half-bandwidth). -/
  R : ℕ
  R_big : 2 * N + 1 ≤ R
  m : MovingFlags.Measurement (⟨f.scale, A⟩ : Growth.ScaledFamily f.I) (j.ramp f) (j.special f s s_mem)
    N R j.d.clock.activity

namespace MeasurementStage
variable {j : CalibrationProblem p} (s : MeasurementStage j)

abbrev w := j.waist s.s s.s_mem
abbrev clock := j.zoom s.f
abbrev batch : Growth.ScaledFamily s.f.I := ⟨s.f.scale, s.A⟩
abbrev K := j.ramp s.f
abbrev S := j.special s.f s.s s.s_mem

lemma S_eq (i : s.f.I) : s.S.height i = s.clock.k i ^ s.s := rfl

/-- Prescribed bit width. -/
abbrev bits (n : ℕ) : ℕ := WeightCut.band s.R (j.plan.K n)

/-- Bit width at the stage refinement (the measuring screen). -/
abbrev band (i : s.f.I) : ℕ := s.bits (s.f.n i)

lemma band_eq : s.band = MovingFlags.screen s.K s.R := rfl

lemma bits_tendsto :
    Tendsto (fun n => (s.bits n : ℝ) * Real.log 2 / Real.log (j.plan.K n))
      j.plan.U (𝓝 (2 * (s.R : ℝ))) :=
  (WeightCut.band_tendsto s.R).comp j.plan.K_grows

lemma weight_tendsto : Tendsto s.batch.weight s.f.V (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp s.f.K_grows)

lemma width_tendsto :
    Tendsto (fun i => s.batch.weight i * s.band i)
      s.f.V (𝓝 (2 * s.R / Real.log 2)) := by
  refine ((s.bits_tendsto.comp s.f.tendsto).div_const _).congr fun i => ?_
  dsimp only [Function.comp_apply]
  rw [div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', div_eq_inv_mul]

/-- Scaled width of ComplexDigits wires. -/
lemma bus_tendsto (L : Type) [Finite L] :
    Tendsto (fun i => s.batch.weight i * width (ComplexDigits (s.band i) L))
      s.f.V (𝓝 (Nat.card L * (4 * (s.R : ℝ)))) := by
  have h := (s.bits_tendsto.comp s.f.tendsto).const_mul 2
  rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h
  refine (h.const_mul (Nat.card L : ℝ)).congr fun i => ?_
  rw [ComplexDigits.width_eq]
  change _ * (2 * (_ * _ / Real.log _)) = (Real.log _)⁻¹ * _
  dsimp only [band]
  ring

lemma bus_bdd (L : Type) [Finite L] :
    ∃ c : ℝ, ∀ᶠ i in s.f.V, s.batch.weight i * width (ComplexDigits (s.band i) L) ≤ c := by
  obtain ⟨c, hc⟩ := exists_gt (Nat.card L * (4 * (s.R : ℝ)))
  exact ⟨c, (s.bus_tendsto L).eventually (ge_mem_nhds hc)⟩

/-- Word register at the calibration plan.
This version uses the caller's ComplexDigits instances. -/
abbrev words (L : Type) [Fintype L] [DecidableEq L] : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Rack :=
  OAI.NumberTheory.Transcendence.Schanuel.Calibration.bandRack (fun n => ComplexDigits (s.bits n) L)

lemma sized_words (L : Type) [Fintype L] [DecidableEq L] : j.plan.Sized (s.words L) :=
  j.plan.sized_bandRack_of_block _ (s.f.sized_block _ (s.bus_bdd L))

lemma warm_words (L : Type) [Fintype L] [DecidableEq L] (n : ℕ) :
    ((s.words L).post j.plan n).Warm :=
  j.plan.warm_bandRack _ n

end MeasurementStage
end OAI.NumberTheory.Transcendence.PadicSchanuel
