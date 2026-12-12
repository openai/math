module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic

/-!
# Compactness and extension of modular plane prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Modular price plane family. -/
def PlaneCones (K : Type) [Field K] : Set (Price K Plane) :=
  {p | p.d = dist ∧ ConeRates (p : Obj K Plane → ℝ)}

class PlaneCompactness : Prop where
  closed (K S : Type) [Field K] : IsClosed {p : Obj K S → ℝ | IsPrice p}
  extend {K F S : Type} [Field K] [Field F] (σ : K →+* F)
    (p : Price K S) :
    ∃ q : Price F S, (∀ x, q (Obj.base σ x) = p x) ∧
      q.d = p.d ∧ ∀ {I : Type} [Finite I] (g : I → S), q.width g = p.width g

  nonempty (K : Type) [Field K] [NumberField K] : (PlaneCones K).Nonempty
  compact (K : Type) [Field K] : IsCompact (PlaneCones K)
  chain (K : Type) [Field K] [NumberField K] (s : Set (Price K Plane))
    (_ : s ⊆ PlaneCones K)
    (_ : IsChain (fun p q => ∀ x, q x ≤ p x) s) :
    ∃ p ∈ PlaneCones K, ∀ q ∈ s, ∀ x, p x ≤ q x

end OAI.NumberTheory.Transcendence.TensorRate
