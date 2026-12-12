module

public import OAI.Analysis.Nash.Basic
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Charts

/-! # Nash parametrizations of algebraic loci -/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Filter OAI.Analysis.Nash Topology

variable {B ι : Type} [Fintype B] [Fintype ι]

/-- Parametrization of an absolute locus by some independent coordinates. -/
structure Parametrizes (w : B → ℂ) (π : ι → B) (p : (ι → ℂ) → B → ℂ) : Prop where
  ai : AlgebraicIndependent ℚ (w ∘ π)
  base : p (w ∘ π) = w
  nash : NashAt (w ∘ π) p
  locus : ∀ᶠ t in 𝓝 (w ∘ π), p t ∈ algLocus qbar w
  left : ∀ᶠ t in 𝓝 (w ∘ π), p t ∘ π = t
  right : ∀ᶠ v in 𝓝 w, v ∈ algLocus ⊥ w → p (v ∘ π) = v

class Parametrization : Prop where
  exists_param {B : Type} [Fintype B] (w : B → ℂ) :
    ∃ (ι : Type) (_ : Fintype ι) (π : ι → B), ∃ p, Parametrizes w π p

end OAI.NumberTheory.Transcendence.IteratedPeriods
