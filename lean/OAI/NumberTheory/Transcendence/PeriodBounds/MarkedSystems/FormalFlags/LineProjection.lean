module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# A projection example

For *Arithmetic estimates* (“projection of a line”).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

namespace LineProjection

variable (K : Type) [Field K]

def bulk {K : Type} [Field K] (s : K) := K ∙ ![s,1]

def front : (Fin 2 → K) →ₗ[K] K :=
  LinearMap.proj 0

def rod : K⸨X⸩ :=
  (PowerSeries.X : K⟦X⟧)

end LineProjection
open LineProjection

structure LineProjectionFormula : Prop where
  away {K : Type} [Field K] (s : K) : s ≠ 0 → (bulk s).map (front K) = ⊤
  bent (K : Type) [Field K] : (bulk 0).map (front K) = ⊥
  center (K : Type) [Field K] :
    ModuleFlag.sp (fun _ => bulk (rod K)) 0 = bulk 0
  pole (K : Type) [Field K] :
    rod K ≠ 0 ∧
    (∀ v ∈ bulk (rod K), front _ v = 1 → v 1 = (rod K)⁻¹) ∧
    (∀ y : K⟦X⟧, (y : K⸨X⸩) ≠ (rod K)⁻¹)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
