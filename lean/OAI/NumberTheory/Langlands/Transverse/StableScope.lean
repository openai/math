module

public import OAI.NumberTheory.Langlands.TransverseStable

/-!
# Stable splitting: simultaneous isos and interval complements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ}

open Filter

/-- A battery property requested by a generic system.
`K` can vary between requests. -/
inductive Request (r : C → ℝ) : (C → Prop) → Prop
| iso {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
    (j : TFun C K) (hm : ∀ X, len K (j X) = r X)
    {U V : K} (hu : j.Covered U) (hv : j.Covered V) (he : len K U = len K V) :
    Request r (fun W => Nonempty (IsoA (U ⊗ₒ j W) (V ⊗ₒ j W)))
| complement {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
    (j : TFun C K) (hm : ∀ X, len K (j X) = r X)
    {U V : K} (hu : j.Covered U) (p : Mor U V) (hp : p.Epic) :
    Request r (fun W => (∃ s, s ≫ₐ (p ▷ₐ j W) = aid _) ∧
      (∃ X, Nonempty (IsoA (V ⊗ₒ j W) (j X))))

def StableScope (r : C → ℝ) : Prop :=
  ∀ (I : Type) [Countable I] (p : I → C → Prop),
    (∀ i, Request r (p i)) →
      ∃ W, r W = 1 ∧ ∀ i, p i W

end OAI.NumberTheory.Langlands.Transverse
