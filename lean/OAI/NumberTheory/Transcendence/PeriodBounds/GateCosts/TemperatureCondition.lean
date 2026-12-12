module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

/-!
# Temperature condition

Price paid for rational tensors in terms of a conic exact price.
See also `OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.ProfileBound`. In using *Arithmetic estimates* A.1 it will
suffice here to apply one part of that condition, only on rationals,
taking an arbitrary witness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice Tensor Flat Filter

/-- Upper bound on rational tensors. -/
def RationalPriceBound {t : ℝ} (P : Thermal t) (v : Profile) : Prop :=
  ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ),
    (∀ a, x a ∈ (⊥ : Subfield ℂ)) → P.ρ L x ≤ v.ρ L x * eu x ^ t

class MatchedTemperature (F : ThermalInput) : Prop where
  charge : F.b.t = F.b.step
  glows : ∀ᶠ i in F.b.U, ∃ v : Profile, v.Tight ∧ OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v ∧ RationalPriceBound (F.price i) v

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
