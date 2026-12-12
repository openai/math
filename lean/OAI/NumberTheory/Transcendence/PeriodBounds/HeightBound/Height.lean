module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
## The height junction

*Arithmetic estimates* Lemma A.6. For every minimal homogeneous modular plane price
(not just one chosen in an existence proof), the height estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound

open Filter
open Tensor OAI.NumberTheory.Transcendence.Schanuel TensorPrice Arith

variable {K S : Type} [Field K]

/-- Convert log-bits to nats (at the zero tensor this is a dummy value 0). -/
def cost (p : Obj K S → ℝ) (x : Obj K S) := p x * Real.log 2

variable [NumberField K]

/-- The local norm, on tensors over the number field. -/
def F (v : Place K) {X : Type} [Fintype X] (t : X → K) : ℝ :=
  if v.base = none then Real.sqrt (∑ x, v.abv (t x) ^ 2)
  else ⨆ x, v.abv (t x)

/-- The obstruction: simultaneous small-norm-plus-discounted-price
decompositions, with a fixed price gap per copy and negative weighted
sum of log-norm allowances per copy, are impossible on high powers.
We even allow omitting places over 2 (subject to the integrality
requirement there). -/
def Height (p : Price K Plane) : Prop :=
  ∀ {X : Type} [Fintype X] (L : Layout Plane X) (t : X → K), t ≠ 0 →
  ∀ (V : Finset (Place K)), (∀ v : Place K, v.base = none → v ∈ V) →
    (∀ v : Place K, v ∉ V → ∀ x, v.abv (t x) ≤ 1) →
  ∀ δ : ℝ, 0 < δ → ∀ a : Place K → ℝ, ∑ v ∈ V, v.weight * a v < 0 →
    ∀ᶠ n : ℕ in atTop, ¬(∀ v ∈ V, ∃ e z : (Fin n → X) → K,
      tpow t n = e + z ∧
      (z ≠ 0 → cost p (Raw.of (L.pow n) z).obj ≤ n * (cost p (Raw.of L t).obj - δ)) ∧
      F v e ≤ Real.exp (n * a v))

/-- Lemma A.6. -/
class Obstruction : Prop where
  obstruction {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (p : Price K Plane) (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p) : Height p

end OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound
