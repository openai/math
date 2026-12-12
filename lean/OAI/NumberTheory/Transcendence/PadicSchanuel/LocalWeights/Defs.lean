module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs

/-!
# Nonarchimedean thermal prices for tensor layouts

A field carries a chosen real-valued nonarchimedean absolute value. The
vector sup norm gives the matrix maximum-entry norm and the operator
bound for matrix contraction. The price is multiplicative under tensor
products and satisfies summation and exact direct sum laws. CompatibleRadixScale
normalizes the direct sum without a temperature correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open scoped Classical Matrix

class UltrametricAbsoluteValue (F : Type) [Field F] where
  ν : AbsoluteValue F ℝ
  ultrametric : IsNonarchimedean ν

/-- Compatibility witness in case of a normed field with the given
absolute value. -/
class UltrametricAbsoluteValue.IsNorm (F : Type) [NormedField F] [UltrametricAbsoluteValue F] : Prop where
  eq (x : F) : UltrametricAbsoluteValue.ν x = ‖x‖

open UltrametricAbsoluteValue

section
variable {F : Type} [Field F] [UltrametricAbsoluteValue F] {X Y : Type}

/-- Sup-norm -/
def vectorSupNorm [Fintype X] (x : X → F) : ℝ :=
  letI : NormedField F := ν.toNormedField
  ‖x‖

/-- Matrix max-entry norm -/
def matrixMaxNorm [Fintype X] [Fintype Y] (M : Matrix X Y F) : ℝ := vectorSupNorm (vec M)

/-- Operator norm bound -/
def EntrywiseNormBound (M : Matrix X Y F) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ i j, ν (M i j) ≤ b

end

/-- Like Profile.Block, arbitrary coefficients. -/
def RespectsBlockDecomposition {I X F : Type} [Zero F] (s : Finset Plane) (L : Layout Plane X)
    (t : I → X → F) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

/-- A finite collection of wire supplies. Accounted in bits:
each supplied term costs ≤ p, and for combining them charge
(collection log size × layout width). -/
def TensorSupplyBound {X F : Type} [Finite X] [Field F] (L : Layout Plane X) (x : X → F)
    (a : ℝ) : Prop :=
  ∃ (s : Finset Plane), s.Nonempty ∧ L.supp ⊆ s ∧
    ∃ (p : ℝ) (I : Type) (_ : Fintype I) (z : I → X → F) (W : I → Wires Plane),
      p + width s * bits I ≤ a ∧ x = ∑ i, z i ∧
      ∀ i, (W i).cost ≤ p ∧ (W i).layout.Res ((W i).tensor F) L (z i)

structure NonarchimedeanPrice (F : Type) [Field F] [UltrametricAbsoluteValue F] (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → F) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  batch {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F} {a : ℝ}
    (h : TensorSupplyBound (LX.prod LY) (vec M) a) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * matrixMaxNorm M ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u) (x : I → X → F) :
    ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, ρ L (x i) ^ u⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → F} (hx : RespectsBlockDecomposition s L x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : 0 < width s) :
    ρ L (∑ i, x i) ^ (width s)⁻¹ = ∑ i, ρ L (x i) ^ (width s)⁻¹

variable {t : ℝ} {F : Type} [Field F] [UltrametricAbsoluteValue F]

/-- Address a price coordinate. -/
structure PriceCoordinate (F : Type) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → F

attribute [instance] PriceCoordinate.fin PriceCoordinate.ne

def NonarchimedeanPrice.eval (P : NonarchimedeanPrice F t) (c : PriceCoordinate F) : ℝ := P.ρ c.layout c.val

instance : TopologicalSpace (NonarchimedeanPrice F t) :=
  TopologicalSpace.induced NonarchimedeanPrice.eval inferInstance

/-- Log nat, default 0 -/
def NonarchimedeanPrice.log (P : NonarchimedeanPrice F t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → F) := Real.log (P.ρ L x)

/-- Thermal upper bounds relative to a profile `v`, an embedding `σ`,
and a subfield `K`. Only the values of σ on K matter. -/
structure LocalProfileBound (P : NonarchimedeanPrice F t) (v : Profile) (σ : ℂ → F)
    (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X)
    {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * vectorSupNorm (σ ∘ x) ^ t

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
