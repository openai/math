module

public import OAI.NumberTheory.Transcendence.Geo.SA.Defs
public import Mathlib.Basic.Complex.Basic

/-! The two coordinates of complex numbers. -/

namespace OAI.NumberTheory.Transcendence.Geo

public instance : SACoord ℂ :=
  ⟨fun f => f = Complex.re ∨ f = Complex.im⟩

end OAI.NumberTheory.Transcendence.Geo
