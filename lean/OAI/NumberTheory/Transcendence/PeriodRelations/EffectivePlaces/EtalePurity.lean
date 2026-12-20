module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.LocalComparison


@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

open Arith.Local CycleClass

/-- Weil II purity input in the required generality (smooth projectives). -/
class EtPure : Prop where
  pure (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (h : p ≠ ℓ) :
    (etaleQ (res (Qpbar p)) ℓ).PureFrob p

universe u

class MasterPure : Prop where
  pure {p : ℕ} [Fact p.Prime] {H : Coh.{u} (res (Qpbar p)) qbar} (h : H.LocalComparison p) :
    H.PureFrob p

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces
