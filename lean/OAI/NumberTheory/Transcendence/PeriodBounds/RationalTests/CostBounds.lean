module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Envelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.EmbeddingData
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.CostRules

/-!
## Paying for matrices and for tensors

Spec; see ChargeScale (including for adaptation credits).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

section
variable {K : Type} [Field K]
variable [NumberField K]

/-- Nonnegativity and inheritance, at positive temperature. -/
structure PriceExtensionBound (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Set Plane) (q : Slip K) : Prop where
  tpos : 0 < t
  nn {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ q.ρ L x
  inh : Inherit B v t s q

end

structure ChargeActs : Prop where
  F_inf {K : Type} [Field K] {X : Type} [NumberField K] [Fintype X]
      (a : NumberField.InfinitePlace K) (x : X → K) : F (.inf a) x = eu (a.embedding ∘ x)
  F_fin {K : Type} [Field K] {X : Type} [NumberField K] [Fintype X] (c : FinPlace K)
      (x : X → K) : F (.fin c) x = letI := nv c; OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x
  F_pos {K : Type} [Field K] {X : Type} [NumberField K] (v : Place K) [Fintype X] {x : X → K}
      (hx : x ≠ 0) : 0 < F v x
  F_mul {K : Type} [Field K] {X Y : Type} [NumberField K] (v : Place K) [Fintype X] [Fintype Y]
      (x : X → K) (y : Y → K) : F v (tmul x y) = F v x * F v y
  pull_eq {K : Type} [Field K] {X Y : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} (h : PriceExtensionBound B v t s q) [Finite X] [Nonempty X] [Finite Y]
      [Nonempty Y] {L : Layout Plane X} {N : Layout Plane Y} (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
      {f : X → Y} (hl : L.Local N f) (hf : Function.Injective f) (y)
      (hy : ∀ j, j ∉ Set.range f → y j = 0) :
      q.ρ L (y ∘ f) = q.ρ N y
  smul {K : Type} [Field K] {X : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} (h : PriceExtensionBound B v t s q) [Finite X] [Nonempty X]
      {L : Layout Plane X} (hL : L.supp ⊆ s) (c : K) (x) :
      q.ρ L (c • x) = v.abv c ^ t * q.ρ L x
  pure {K : Type} [Field K] {X Y : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} (h : PriceExtensionBound B v t s q) [Fintype X] [Nonempty X] [Fintype Y]
      [Nonempty Y] {L : Layout Plane X} {N : Layout Plane Y} (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
      {M : Matrix X Y K} {r : ℝ}
      (hM : (L.prod N).Pure (vec M)) (hr : op v M ≤ r) (y) :
      q.ρ L (M *ᵥ y) ≤ r ^ t * q.ρ N y
  move {K : Type} [Field K] {X Z : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} (h : PriceExtensionBound B v t s q) [Fintype X] [Nonempty X] [Fintype Z]
      [Nonempty Z] (R : Layout Plane Z)
      (a b : Plane)
      (ha : ((Layout.atom a X).prod R).supp ⊆ s)
      (hb : ((Layout.atom b X).prod R).supp ⊆ s) (x) :
      q.ρ ((Layout.atom a X).prod R) x ≤
        2 ^ (dist a b * bits X) * q.ρ ((Layout.atom b X).prod R) x

structure ClauseActs : Prop where
  mul {K : Type} [Field K] {X Y : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (h : Principles B v t s q) (ht : 0 < t) {L : Layout Plane X} {N : Layout Plane Y}
      (hL : L.supp ⊆ s) (hN : N.supp ⊆ s) (x y) :
      q.ρ (L.prod N) (tmul x y) = q.ρ L x * q.ρ N y
  trust {K : Type} [Field K] {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ} {s : Set Plane}
      {q : Slip K} (h : Principles B v t s q) (ht : 0 < t) : PriceExtensionBound B v t s q
  lower {K : Type} [Field K] {X : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} [Finite X] [Nonempty X] (h : Principles B v t s q) (ht : 0 < t)
      {L : Layout Plane X} (hL : L.supp ⊆ s) (x) (i : X) : v.abv (x i) ^ t ≤ q.ρ L x
  pos {K : Type} [Field K] {X : Type} {B : ConicProfile K} [NumberField K] {v : Place K} {t : ℝ}
      {s : Set Plane} {q : Slip K} [Finite X] [Nonempty X] (h : Principles B v t s q) (ht : 0 < t)
      {L : Layout Plane X} (hL : L.supp ⊆ s) {x} (hx : x ≠ 0) :
      0 < q.ρ L x

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
