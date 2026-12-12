module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection

/-!
# From archimedean ceiling to the MatchedTemperature condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open ExactCosts Arith

lemma Ceiling.matchedTemperature {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {s : Set RPlace} (D : Roof K s) (F : ThermalInput)
    (h : Ceiling D none F.C) (charge : F.b.t = F.b.step) : F.MatchedTemperature := by
  refine ⟨charge,h.mono ?_⟩
  rintro i ⟨Q,c,m⟩
  refine ⟨D.bench.z,D.bench.tight,D.bench.conic,?_⟩
  intro X _ _ L x hx
  have H j : x j ∈ (Rat.castHom ℂ).fieldRange := (show ⊥ ≤ (Rat.castHom ℂ).fieldRange from bot_le) (hx j)
  choose a he using H
  rw [show x = fun j => (a j : ℂ) from (funext he).symm]
  refine (m L a).trans_le ?_
  simpa only [ConicProfile.ρ, Function.comp_def, map_ratCast] using! c L a

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
