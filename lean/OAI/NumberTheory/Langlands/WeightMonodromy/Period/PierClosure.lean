module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.CompassClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PierProof
import OAI.NumberTheory.Langlands.ContactSumClosure

/-! Closing the label selection for period arithmetic. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PNT _root_.NumberField Real

public theorem pier [DiscBound] : PierAPI := by
  have := localContactSum
  refine pier_of_compass compassAPI fun bad =>
    ⟨∑ p ∈ bad, log (p : ℕ), fun K h => ?_⟩
  have he : log (rootDiscr K) = logRD K := by
    -- same computation as log_rd in incidence
    unfold logRD
    have : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
    rw [rootDiscr_def, Int.cast_abs, log_rpow this, div_eq_inv_mul]
  rw [he, add_comm]
  apply DiscBound.upper
  intro v hv
  simpa only [Equiv.symm_apply_apply] using h (FinPlace.ratEquiv v) hv

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
