module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TestConsequence
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.EmbeddingWeights
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Averaging
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

/-!
## Further properties at the envelope

In the context of *Arithmetic estimates* §A.9 we include as well:

* `ExtendsPrices`, extension for all admissible prices, uniformly.
* `TameTotals`, ordinary sum bounds. Even just from very local
  charge rules (specifically, at the tag legs).
* `Mill`, conclusion of Theorem A.1 for fixed H as in §A.5
  (and product formula including labels).
* `HeatScreen`, including harmonic comparison.

With adaptations from ChargeScale (movement and pullback rules) and
Schanuel.ThermalPrice.Disk (maximum principle).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

open scoped Matrix.Norms.L2Operator

variable {E : Type}

/-- Norms at a local field. -/
structure Tests (E : Type) where
  vector {X : Type} [Fintype X] : (X → E) → ℝ
  operator {X Y : Type} [Fintype X] [Fintype Y] : Matrix X Y E → ℝ

def Tests.arch : Tests ℂ := ⟨eu, (‖·‖)⟩

def Tests.finite (E : Type) [Field E] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue E] : Tests E := ⟨OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm⟩

section Extension
variable [NumberField K] [NormedField E]

/-- A slip over E, extending q (on s). -/
structure ArchLimitData (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Finset Plane)
    (σ : K →+* E) (T : Tests E) (q : Slip K) (p : Slip E) : Prop where
  extendsPrice {X : Type} [Finite X] [Nonempty X]
      (L : Layout Plane X) (hL : L.supp ⊆ s) (x : X → K) :
    p.ρ L (σ ∘ x) = q.ρ L x
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s) :
    p.ρ L 0 = 0
  pos {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s)
      {x} (hx : x ≠ 0) :
    0 < p.ρ L x
  mul {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (N : Layout Plane Y) (hN : N.supp ⊆ s) (x y) :
    p.ρ (L.prod N) (tmul x y) = p.ρ L x * p.ρ N y
  smul {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s) (c : E) (x) :
    p.ρ L (c • x) = ‖c‖ ^ t * p.ρ L x
  adds : Adds t s p
  inheritOp {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (N : Layout Plane Y) (hN : N.supp ⊆ s)
      (M : Matrix X Y K) (y : Y → E) :
    p.ρ L (M.map σ *ᵥ y) ≤ B.ρ (L.prod N) (vec M) * op v M ^ t * p.ρ N y
  kernel {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (N : Layout Plane Y) (hN : N.supp ⊆ s)
      (M : Matrix X Y E) (hm : (L.prod N).Pure (vec M)) (y) :
    p.ρ L (M *ᵥ y) ≤ T.operator M ^ t * p.ρ N y
  pull {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (N : Layout Plane Y) (hN : N.supp ⊆ s)
      {f : X → Y} (hl : L.Local N f) (hf : Function.Injective f) (y)
      (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    p.ρ L (y ∘ f) = p.ρ N y
  move {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
      (R : Layout Plane Z) (a b : Plane)
      (ha : ((Layout.atom a X).prod R).supp ⊆ s)
      (hb : ((Layout.atom b X).prod R).supp ⊆ s) (x) :
    p.ρ ((Layout.atom a X).prod R) x ≤
      2 ^ (dist a b * bits X) * p.ρ ((Layout.atom b X).prod R) x
  /-- Direct sum rule wherever given originally.
  We can even look at arbitrary fixed blocks or zero patterns. -/
  direct {I X : Type} [Fintype I] [Finite X] [Nonempty X]
      (L : Layout Plane X) (hL : L.supp ⊆ s) (w : ℝ) (y : I → X → E)
      (hy : ∀ z : I → X → K, (∀ i j, y i j = 0 → z i j = 0) →
        OAI.NumberTheory.Transcendence.TensorRate.SoftEq w (q.ρ L (∑ i, z i)) (fun i => q.ρ L (z i))) :
    OAI.NumberTheory.Transcendence.TensorRate.SoftEq w (p.ρ L (∑ i, y i)) (fun i => p.ρ L (y i))

/-- Extending admissible prices to E, uniformly. -/
def Flow (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Finset Plane)
    (σ : K →+* E) (T : Tests E) : Prop :=
  let w := width s + t
  ∃ f : Ad B v t s → Slip E, (∀ p, ArchLimitData B v t s σ T p.val (f p)) ∧
    ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
      Continuous (Function.uncurry fun p => (f p).ρ L) ∧
      ∃ C : ℝ, ∀ p x y,
        |(f p).ρ L x ^ w⁻¹ - (f p).ρ L y ^ w⁻¹| ≤ (f p).ρ L (x - y) ^ w⁻¹ ∧
        (f p).ρ L (x - y) ^ w⁻¹ ≤ C * T.vector (x - y) ^ (t/w)

end Extension

class ExtendsPrices : Prop where
  arch {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
      (B : ConicProfile K) (a : NumberField.InfinitePlace K) {t} (ht : 0 < t)
      (s : Finset Plane) (σ : K →+* ℂ) (hd : DenseRange σ) (hn : ∀ k, ‖σ k‖ = a k) :
    Flow B (.inf a) t s σ .arch
  finite {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
      (B : ConicProfile K) (c : FinPlace K) {t} (ht : 0 < t) (s : Finset Plane)
      {E : Type} [NormedField E] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue E] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm E]
      (σ : K →+* E) (hd : DenseRange σ) (hn : ∀ k, ‖σ k‖ = c.abv k) :
    Flow B (.fin c) t s σ (.finite E)

section Ordinary

/-- Tagging a tuple of tensors, to give a direct sum.
Same format on input; blocks in a larger format on output. -/
def Tagged (s : Finset Plane)
    (L : Layout Plane X) (x : I → X → K)
    (N : Layout Plane Y) (y : I → Y → K) : Prop :=
  ∃ e : ((∀ a ∈ s, I) × X) ≃ Y,
    (∀ a j k, N.rel a (e j) (e k) ↔ (∀ h : a ∈ s, j.1 a h = k.1 a h) ∧ L.rel a j.2 k.2) ∧
    ∀ i j, y i (e j) = if j.1 = (fun _ _ => i) then x i j.2 else 0

/-- Some short hypotheses to derive ordinary sum bounds (plus scaling
at infinity). Direct sum rule at width w, local monotonicity for
contracting rows. -/
structure Sand (T : Tests K) (s : Finset Plane) (q : Slip K) (w : ℝ) : Prop where
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s) :
    q.ρ L 0 = 0
  pos {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
      (hL : L.supp ⊆ s) {x} (hx : x ≠ 0) :
    0 < q.ρ L x
  direct {I X Y : Type} [Fintype I] [Nonempty I]
      [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      (L : Layout Plane X) (hL : L.supp ⊆ s) (x : I → X → K)
      (N : Layout Plane Y) (hN : N.supp ⊆ s) (y : I → Y → K)
      (tag : Tagged s L x N y) :
    OAI.NumberTheory.Transcendence.TensorRate.SoftEq w (q.ρ N (∑ i, y i)) (fun i => q.ρ L (x i))
  row {I X : Type} [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
      (L : Layout Plane X) (hL : L.supp ⊆ s) (a : Plane) (ha : a ∈ s)
      (r : I → K) (hr : T.operator (rowMap r) ≤ 1) :
    let N := (Layout.atom a I).prod L
    let M := pour X r
    N.supp ⊆ s → (L.prod N).Pure (vec M) → T.operator M ≤ 1 →
      ∀ y, q.ρ L (M *ᵥ y) ≤ q.ρ N y

/-- Ordinary sum inequality (unless w ≤ 0, read instead the max law). -/
def SoftTotal {I : Type} [Fintype I] (w y : ℝ) (x : I → ℝ) : Prop :=
  if 0 < w then y ^ w⁻¹ ≤ ∑ i, x i ^ w⁻¹
  else ∀ b : ℝ, 0 ≤ b → (∀ i, x i ≤ b) → y ≤ b

end Ordinary

class TameTotals : Prop where
  arch (s : Finset Plane) (hs : s.Nonempty) {t} (ht : 0 < t)
      (q : Slip ℂ) (h : Sand .arch s q (width s + t/2))
      {I X : Type} [Fintype I] [Finite X] [Nonempty X]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (scale : ∀ (c : ℂ) x, q.ρ L (c • x) = ‖c‖ ^ t * q.ρ L x)
      (x : I → X → ℂ) :
    let w := width s + t/2
    let d := s.card * (t/2)
    let r := q.ρ L
    SoftTotal (w+d) (r (∑ i, x i)) (fun i => r (x i)) ∧
      ∀ p : I → ℝ, (∀ i, 0 < p i) → (∑ i, p i) ≤ 1 →
        SoftTotal w (r (∑ i, x i)) (fun i => r (x i) / p i ^ d)
  finite (s : Finset Plane) (hs : s.Nonempty)
      {E : Type} [Field E] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue E] (q : Slip E)
      (h : Sand (.finite E) s q (width s))
      {I X : Type} [Fintype I] [Finite X] [Nonempty X]
      (L : Layout Plane X) (hL : L.supp ⊆ s)
      (x : I → X → E) :
    SoftTotal (width s) (q.ρ L (∑ i, x i)) (fun i => q.ρ L (x i))

open TensorPrice

/-- The global result with fixed exact price. Also
with the product inequality paying for labels. -/
class Mill : Prop where
  fixed {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
      (p : Price K Plane) (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p) :
    ∃ P : Prices K, Matches p P.bench ∧
      ∀ (t : ℝ) (ht : 0 < t),
      ∀ {X : Type} [Finite X] [Nonempty X]
        (L : Layout Plane X) (x : X → K), x ≠ 0 →
        ∀ k, HasLabels k (Raw.of L x).obj →
          k * t / 2 * Real.log 2 ≤
            ∑' v, (serve (north K) (P.portion t ht)).net v L x

open InnerProductSpace Metric

/-- Harmonic comparison, and disk maximum principle.
Here for all individual thermal prices at infinity. -/
class HeatScreen : Prop where
  disk {X : Type} [Fintype X] [Nonempty X]
      {t} (P : Thermal t) (L : Layout Plane X)
      (c : ℂ) {r : ℝ} (hr : 0 < r) {f : ℂ → X → ℂ}
      (hf : DiffContOnCl ℂ f (ball c r)) :
    let cost z := P.ρ L (f z)
    (∀ g : ℂ → ℝ, HarmonicContOnCl g (ball c r) →
      (∀ z ∈ sphere c r, cost z ≤ Real.exp (g z)) →
      ∀ z ∈ closedBall c r, cost z ≤ Real.exp (g z)) ∧
      (∀ b, (∀ z ∈ sphere c r, cost z ≤ b) →
        ∀ z ∈ closedBall c r, cost z ≤ b)

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After
