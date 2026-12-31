module

public import OAI.NumberTheory.Langlands.Price.Distance
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Holomorphic families of prices
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology

variable {C : TriCat.{0}} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic family (the prices are not required complete).
Local finite dimensionality and continuity ensure the local charge is
bounded and differentiable within a finite dimensional space of charges. -/
structure HoloOn (p : E → Price C) (s : Set E) : Prop where
  continuousOn : ContinuousOn p s
  differentiableOn (X : C) : DifferentiableOn ℂ (fun z => (p z).Z X) s
  finite (z) : z ∈ s → ∃ V : Submodule ℂ (C → ℂ), V.FG ∧ ∀ᶠ w in 𝓝[s] z, (p w).Z ∈ V

end OAI.NumberTheory.Langlands.Price
