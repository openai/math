module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.LineProjection
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# A projection example

Cf. FlagInterpolation.Shine and Afterimage for related lines.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open LineProjection PowerSeries
variable {K : Type} [Field K]

private theorem key {s : K} {v : Fin 2 → K} (h : v ∈ bulk s) : v 0 = v 1 * s := by
  obtain ⟨_,rfl⟩ := Submodule.mem_span_singleton.mp h
  simp

theorem LineProjectionFormula.of_prerequisites : LineProjectionFormula where
  away s h := by simpa [bulk, Submodule.map_span, front] using h
  bent _ := by simp [bulk, Submodule.map_span, front]
  center K := by
    intro inst
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨v,h,rfl⟩
      change latticeCoord v ∈ bulk (rod K) at h
      have e : v 0 = v 1 * X :=
        FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩ (by rw [map_mul]; exact key h)
      refine Submodule.mem_span_singleton.mpr ⟨centerCoord v 1,?_⟩
      funext i; fin_cases i <;> simp [centerCoord_apply, e]
    · refine ⟨![X,1],?_,?_⟩
      · refine Submodule.mem_span_singleton.mpr ⟨1,?_⟩
        funext i; fin_cases i <;> simp [rod,latticeCoord_apply]
      · funext i; fin_cases i <;> simp [centerCoord_apply]
  pole K := by
    intro inst
    have inj := FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩
    have ne : rod K ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
    refine ⟨ne,fun v h e => eq_inv_of_mul_eq_one_left ((key h).symm.trans e),fun y e => ?_⟩
    change algebraMap K⟦X⟧ K⸨X⸩ y = _ at e
    have : y * X = 1 := inj (by rw [map_mul, map_one, e]; exact inv_mul_cancel₀ ne)
    simpa using congrArg constantCoeff this

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
