module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale.PowerBounds
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.Radix

/-!
# Orders of roots of unity for flag measurements

Choose the order of the roots of unity as a prime power determined by the
measurement bandwidth. Its growth exponent follows from the bandwidth estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage

open OAI.NumberTheory.Transcendence.Schanuel Filter

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts]
variable {j : CalibrationProblem p} (s : MeasurementStage j)

lemma bits_size :
    j.d.clock.HasPowerOrder (fun n => (2 : ℝ) ^ s.bits n) (2 * s.R) :=
  GrowthScale.hasPowerOrder_iff_log.mpr ⟨.of_forall (fun _ => by positivity), by
    simp_rw [Real.log_pow]
    exact s.bits_tendsto⟩

variable (L : ℕ)

/-- The order of the roots of unity. -/
abbrev rootsOfUnityOrder (n : ℕ) : ℕ := L ^ MatrixModels.depth L (s.bits n)

lemma rootsOfUnityOrder_growth [Fact L.Prime] :
    j.d.clock.HasPowerOrder (fun n => (s.rootsOfUnityOrder L n : ℝ)) (2 * s.R) := by
  have hpos : (0 : ℝ) < L := by exact_mod_cast (Fact.out : L.Prime).pos
  constructor
  · refine s.bits_size.rate.of_le (.of_forall fun n => ⟨by positivity, ?_⟩)
    exact_mod_cast MatrixModels.pow_depth_le L _
  · refine (s.bits_size.hi.div_const hpos).of_le (.of_forall fun n => ?_)
    apply (div_le_iff₀ hpos).mpr
    dsimp only
    exact_mod_cast (MatrixModels.lt_pow_depth_mul L _).le

end OAI.NumberTheory.Transcendence.PadicSchanuel.MeasurementStage
