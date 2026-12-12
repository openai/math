module

public import OAI.NumberTheory.Transcendence.Deep.Weil.BettiTheory
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.FinType

/-! Upper boundedness input. -/

namespace OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti

public theorem Bounded.assemblyStep [Betti.AnRegular] : Bounded where
  bound X := by
    obtain ⟨d,h⟩ := (X.mvFinite stdC).exists_bound
    exact ⟨d,h.vanishing ℂ⟩

end OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti
