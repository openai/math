module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Aligning Čech cocycles with deck representations

For *Arithmetic estimates*. See also:
* Previous all-frames approach: AtlasNext PrHarp.
* Specific bundle trivializations: SurfaceMetric (CargoSpec).

Here we use the ordinary cocycle convention with an open covering;
no restrictions on its cardinality or the topology of overlaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Cech

open Set Filter Topology SurfaceMetric
open scoped unitInterval

universe u v

variable {S T : Type}

section

variable {α : Type u} {G : Type v} [Group G]

structure Cover [TopologicalSpace S] (U : α → Set S) : Prop where
  op (i) : IsOpen (U i)
  cov (x : S) : ∃ i, x ∈ U i

/-- `θ i j` transports from chart `i` to chart `j`. -/
structure Cocycle [TopologicalSpace S] (U : α → Set S) (θ : α → α → S → G) : Prop
    extends Cover U where
  self : ∀ ⦃i x⦄, x ∈ U i → θ i i x = 1
  trans : ∀ ⦃i j k x⦄, x ∈ U i → x ∈ U j → x ∈ U k → θ j k x * θ i j x = θ i k x
  lc : ∀ ⦃i j x⦄, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, θ i j y = θ i j x

/-- Flat frame along a map. -/
structure Parallel (U : α → Set S) (θ : α → α → S → G)
    [TopologicalSpace T] (q : T → S) (b : α → T → G) : Prop where
  lc : ∀ ⦃i x⦄, q x ∈ U i → ∀ᶠ y in 𝓝 x, b i y = b i x
  change : ∀ ⦃i j x⦄, q x ∈ U i → q x ∈ U j → θ i j (q x) * b i x = b j x

/-- Align chart coordinates with a monodromy presentation:
`b i x` transports from the coordinate upstairs at `x` to that of chart `i` downstairs. -/
structure Aligned (U : α → Set S) (θ : α → α → S → G)
    [TopologicalSpace T] (q : T → S) (ρ : deck q →* G) (b : α → T → G) : Prop
    extends Parallel U θ q b where
  compat : ∀ (γ : deck q) ⦃i x⦄, q x ∈ U i → b i (γ.val x) * ρ γ = b i x

variable {X : Type v} [MetricSpace X]

/-- A section in the local coordinates (`g i` read on `U i`). -/
def Section (U : α → Set S) (θ : α → α → S → X ≃ᵢ X) (g : α → S → X) : Prop :=
  ∀ ⦃i j x⦄, x ∈ U i → x ∈ U j → θ i j x (g i x) = g j x

def Sees (U : α → Set S) (q : T → S) (b : α → T → X ≃ᵢ X) (f : T → X)
    (g : α → S → X) : Prop :=
  ∀ ⦃i x⦄, q x ∈ U i → b i x (f x) = g i (q x)

variable [TopologicalSpace S] [TopologicalSpace T]

/-- For deck-first constructions: chart domains with sheets. -/
structure Sheets (U : α → Set S) (q : T → S) (s : α → S → T) : Prop extends Cover U where
  continuous (i) : ContinuousOn (s i) (U i)
  proj : ∀ ⦃i x⦄, x ∈ U i → q (s i x) = x

/-- Properties given a based alignment. -/
structure BasedFacts (U : α → Set S) (θ : α → α → S → G)
    (q : T → S) (ρ : deck q →* G) (b : α → T → G)
    (i₀ : α) (x₀ : T) : Prop where
  unique {ρ' b'} : Aligned U θ q ρ' b' → b' i₀ x₀ = 1 →
    ρ' = ρ ∧ ∀ i x, q x ∈ U i → b' i x = b i x
  preserve (P : G → Prop) : P 1 →
    (∀ i j x, x ∈ U i → x ∈ U j → ∀ g, P g → P (θ i j x * g)) →
    (∀ i x, q x ∈ U i → P (b i x) ∧ P ((b i x)⁻¹)) ∧ ∀ γ, P (ρ γ)
  parallel (p : Path (q x₀) (q x₀)) : ∃ v, Parallel U θ p v ∧ v i₀ 0 = 1 ∧
    ∀ w, Parallel U θ p w → w i₀ 0 = 1 → ∀ i t, p t ∈ U i → w i t = v i t
  lift_loop (γ : deck q) (p : Path (q x₀) (q x₀)) (ℓ : Path x₀ (γ.val x₀))
      (_ : ∀ t, q (ℓ t) = p t) :
    ∀ v, Parallel U θ p v → v i₀ 0 = 1 → v i₀ 1 = (ρ γ)⁻¹
  holonomy (g : G) :
    g ∈ ρ.range ↔ ∃ p : Path (q x₀) (q x₀), ∃ v, Parallel U θ p v ∧ v i₀ 0 = 1 ∧ v i₀ 1 = g

structure FieldFacts (U : α → Set S) (θ : α → α → S → X ≃ᵢ X)
    (q : T → S) (ρ : deck q →* (X ≃ᵢ X)) (b : α → T → X ≃ᵢ X) : Prop where
  of_sees {f g} : Sees U q b f g → Equivariant ρ f ∧ Section U θ g
  lift {g} : Section U θ g → ∃ f, Sees U q b f g
  descend {f} : Equivariant ρ f → ∃ g, Sees U q b f g
  unique {f g f' g'} : Sees U q b f g → Sees U q b f' g' →
    (f = f' ↔ ∀ i, EqOn (g i) (g' i) (U i))

/-- Properties for a regular cover. -/
structure Rules (q : T → S) : Prop where
  align {α : Type u} {G : Type v} [Group G] [SimplyConnectedSpace T]
      {U : α → Set S} {θ : α → α → S → G} (h : Cocycle U θ)
      {i₀ x₀} (hx : q x₀ ∈ U i₀) :
    ∃ ρ b, Aligned U θ q ρ b ∧ b i₀ x₀ = 1
  based {α : Type u} {G : Type v} [Group G]
      {U : α → Set S} {θ : α → α → S → G} (h : Cocycle U θ)
      {i₀ x₀} (hx : q x₀ ∈ U i₀) {ρ b} (a : Aligned U θ q ρ b) (hb : b i₀ x₀ = 1) :
    BasedFacts U θ q ρ b i₀ x₀
  fields {α : Type u} {X : Type v} [MetricSpace X]
      {U : α → Set S} {θ : α → α → S → X ≃ᵢ X} (h : Cocycle U θ)
      {ρ b} (a : Aligned U θ q ρ b) :
    FieldFacts U θ q ρ b
  sheets : ∃ U : T → Set S, ∃ s, Sheets U q s ∧ ∀ i, q i ∈ U i ∧ s i (q i) = i
  present {α : Type u} {U : α → Set S} {s} (hs : Sheets U q s)
      {X : Type v} [MetricSpace X] (ρ : deck q →* (X ≃ᵢ X)) :
    ∃ θ b, Cocycle U θ ∧ Aligned U θ q ρ b ∧
      (∀ i x, q x ∈ U i → ∀ γ : deck q, γ.val x = s i (q x) → b i x = ρ γ) ∧
      (∀ i j x, x ∈ U i → x ∈ U j →
        ∀ γ : deck q, γ.val (s i x) = s j x → θ i j x = ρ γ)

end

/-- Alignment dictionary on locally path-connected spaces. -/
def Dictionary : Prop :=
  ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [LocallyPathConnectedSpace S] {q : T → S}, Reg q → Rules.{u,v} q

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Cech
