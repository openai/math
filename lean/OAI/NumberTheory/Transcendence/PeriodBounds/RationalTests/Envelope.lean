module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Height
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices

/-!
## The thermal envelope

*Arithmetic estimates* §A; especially A.10, A.11 and simultaneous selection.
As in `Schanuel.ThermalPrice` and `PadicSchanuel.LocalWeights`, we mostly
store prices in exp units, zero on zero, rather than log price
(−∞ on zero). Logarithms natural here, dummy log value at zero.
Cold prices (`ConicProfile`) are exactly the price data of
*Theorem* A.1 **item 1**; see also `OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan`.

See `Envelope` and `Selection` for statements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open ExactCosts HeightBound Arith
open MeasureTheory TopologicalSpace Filter Topology
open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K]

/-- Local operator norm of a K-matrix. -/
def op (v : Place K) {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y K) : ℝ :=
  match v with
  | .inf a => VolumeComparison.opNorm none (M.map a.embedding)
  | .fin _ => F v (vec M)

section
variable (B : ConicProfile K) (v : Place K) (t : ℝ)
variable {X : Type} [Fintype X] (L : Layout Plane X)

/-- Cap: on nonzero tensors, exponential of H + t log F. -/
def cap (x : X → K) : ℝ :=
  B.ρ L x * F v x ^ t

/-- One decomposition, with bounds on length and cap per term. -/
def Cut (x : X → K) (k a : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (y : I → X → K),
    (Fintype.card I : ℝ) ≤ k ∧ (∀ i, cap B v t L (y i) ≤ a) ∧ ∑ i, y i = x

/-- Short decompositions, with per-copy cap bounded asymptotically
by a (for nonzero x the cap rate is in log units). -/
def Short (x : X → K) (a : ℝ) : Prop :=
  ∀ b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Cut B v t (L.pow n) (tpow x n)
      (Real.exp (n * ε)) (Real.exp (n * b))

/-- Short decompositions even just frequently. -/
def Cheap (x : X → K) (a : ℝ) : Prop :=
  ∀ b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ n : ℕ in atTop, Cut B v t (L.pow n) (tpow x n)
      (Real.exp (n * ε)) (Real.exp (n * b))

end

section
variable (B : ConicProfile K) (v : Place K) (t w : ℝ)
variable {X : Type} [Fintype X] (L : Layout Plane X)

/-- In 1/w units. -/
def costs (x : X → K) : Set ℝ :=
  {c | ∃ (I : Type) (_ : Fintype I) (y : I → X → K),
    ∑ i, y i = x ∧ c = ∑ i, cap B v t L (y i) ^ w⁻¹}

/-- In 1/w units: exp(r/w). -/
def root (x : X → K) : ℝ := sInf (costs B v t w L x)

end

/-- A real-valued function on tensors (regardless of site set).
For prices: price in exp units (and zero outside allowed sites). -/
def Slip (K : Type) := OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PriceCoordinate K → ℝ

namespace Slip
variable {F : Type}

def ρ (q : Slip F) {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → F) : ℝ :=
  q { X := X, layout := L, val := x }

instance : TopologicalSpace (Slip F) :=
  inferInstanceAs (TopologicalSpace (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PriceCoordinate F → ℝ))

instance : MeasurableSpace (Slip F) := borel _
instance : BorelSpace (Slip F) := ⟨rfl⟩
end Slip

/-- Inheritance (including spectator by treating an enlarged kernel).
Equivalent to the uniform rule: the uniform cold cost of a nonzero
matrix, exponentiated, is the cold price of the kernel tensor. -/
def Inherit (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Set Plane) (q : Slip K) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (_hL : L.supp ⊆ s)
    (N : Layout Plane Y) (_hN : N.supp ⊆ s) (M : Matrix X Y K) (y),
    q.ρ L (M *ᵥ y) ≤ B.ρ (L.prod N) (vec M) * op v M ^ t * q.ρ N y

/-- Ordinary sum upper bound at parameter W+t. -/
def Adds (t : ℝ) (s : Finset Plane) (q : Slip K) : Prop :=
  ∀ {X I : Type} [Finite X] [Nonempty X] [Fintype I]
    (L : Layout Plane X), L.supp ⊆ s →
    ∀ x : I → X → K,
      q.ρ L (∑ i, x i) ^ (width s + t)⁻¹ ≤ ∑ i, q.ρ L (x i) ^ (width s + t)⁻¹

@[mk_iff]
structure Principles (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Set Plane) (q : Slip K) : Prop where
  nn {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ q.ρ L x
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : q.ρ L 0 = 0
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (hL : ∀ i, (L i).supp ⊆ s) (x) :
    q.ρ (Layout.pi L) (tpi x) = ∏ i, q.ρ (L i) (x i)
  inheritOp : Inherit B v t s q

/-- A quote obeys good rules on the whole plane. -/
structure Quote (B : ConicProfile K) (v : Place K) (t : ℝ) (q : Slip K) : Prop extends
    Principles B v t Set.univ q where
  adds (s) : Adds t s q
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    q.ρ L x ≤ cap B v t L x

/-- Define by the supremum formula. We show it's the $r$-limit,
justifying the characterization. -/
def peak (B : ConicProfile K) (v : Place K) (t : ℝ) : Slip K :=
  fun c => sSup {a | ∃ q, Quote B v t q ∧ q.ρ c.layout c.val = a}

/-- Paper definition of an admissible price on s.
Positivity off zero follows already from `Principles`. -/
@[mk_iff]
structure Admissible (B : ConicProfile K) (v : Place K) (t : ℝ)
    (s : Finset Plane) (q : Slip K) : Prop extends Principles B v t s q where
  adds : Adds t s q
  outside {X} [Finite X] [Nonempty X] (L : Layout Plane X) (h : ¬ L.supp ⊆ s) (x) :
    q.ρ L x = 0
  le_peak {X} [Finite X] [Nonempty X] (L : Layout Plane X) (h : L.supp ⊆ s) (x) :
    q.ρ L x ≤ (peak B v t).ρ L x

/-- Facts about exp(r/w). -/
structure RootRules (B : ConicProfile K) (v : Place K) (t w : ℝ) : Prop where
  glb {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    IsGLB (costs B v t w L x) (root B v t w L x)
  zero {X} [Fintype X] [Nonempty X] (L : Layout Plane X) :
    root B v t w L 0 = 0
  lower {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    (F v x ^ t) ^ w⁻¹ ≤ root B v t w L x
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    root B v t w L x ≤ cap B v t L x ^ w⁻¹
  mul {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (N : Layout Plane Y) (x y) :
    root B v t w (L.prod N) (tmul x y) ≤ root B v t w L x * root B v t w N y
  adds {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
    (L : Layout Plane X) (x : I → X → K) :
    root B v t w L (∑ i, x i) ≤ ∑ i, root B v t w L (x i)
  relabel {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (N : Layout Plane Y) (e : X ≃ Y) (y) :
    root B v t w (N.comap e) (y ∘ e) = root B v t w N y

/-- The thermal envelope. -/
structure Market (B : ConicProfile K) (v : Place K) (t : ℝ) : Prop where
  root_rules {w} (hw : t ≤ w) : RootRules B v t w

  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : (peak B v t).ρ L 0 = 0
  lower {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    F v x ^ t ≤ (peak B v t).ρ L x
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    (peak B v t).ρ L x ≤ cap B v t L x

  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    (peak B v t).ρ (Layout.pi L) (tpi x) ≤ ∏ i, (peak B v t).ρ (L i) (x i)
  pow {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x n) :
    (peak B v t).ρ (L.pow n) (tpow x n) = ((peak B v t).ρ L x) ^ n
  adds (s) : Adds t s (peak B v t)
  shift {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x z) :
    (peak B v t).ρ (L.map (z + ·)) x = (peak B v t).ρ L x
  inheritOp : Inherit B v t Set.univ (peak B v t)

  limit (s : Finset Plane) {X} [Fintype X] [Nonempty X]
    (L : Layout Plane X) (h : L.supp ⊆ s) {x} (hx : x ≠ 0) :
    let w := width s + t
    Tendsto (fun n : ℕ =>
      Real.log (root B v t w (L.pow n) (tpow x n)) * w / n)
      atTop (𝓝 (Real.log ((peak B v t).ρ L x)))

  short {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      Cut B v t (L.pow n) (tpow x n)
        (Real.exp (n * ε n)) (((peak B v t).ρ L x * Real.exp (ε n)) ^ n)
  cheap {X} [Fintype X] [Nonempty X] (L : Layout Plane X) (x a)
    (h : Cheap B v t L x a) :
    (peak B v t).ρ L x ≤ Real.exp a

  compact (s) : IsCompact {q | Admissible B v t s q}
  attains (s : Finset Plane) {X} [Finite X] [Nonempty X]
    (L : Layout Plane X) (h : L.supp ⊆ s) (x) :
    ∃ q : Slip K, Admissible B v t s q ∧ q.ρ L x = (peak B v t).ρ L x

/-- A.10 and surrounding results. -/
class Envelope : Prop where
  law {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (B : ConicProfile K) (v : Place K) {t : ℝ} (ht : 0 < t) :
    Market B v t

open TensorPrice

/-- Price agreement on the number field.
`p` prices in bits, `B` prices in nats (`B.log`). -/
def Matches (p : Price K Plane) (B : ConicProfile K) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x),
    cost p (Raw.of L x).obj = B.log L x

/-- Having k binary labels as factors.
Objects identify reindexed tensors, and conflate all zero tensors. -/
def HasLabels (k : ℕ) (x : Obj K Plane) : Prop :=
  ∃ s : Fin k → Finset Plane, (∀ i, (s i).Nonempty) ∧
    (∏ i, (Raw.label K (Subtype.val : s i → Plane) (Fin 2)).obj) ∣ x

/-- A.11 lower bound, including convergence. -/
def LabelsBound (B : ConicProfile K) (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x), x ≠ 0 →
    ∀ k, HasLabels k (Raw.of L x).obj →
    let f (v : Place K) := v.weight * (Real.log ((peak B v t).ρ L x) - B.log L x)
    Summable f ∧ k * t / 2 * Real.log 2 ≤ ∑' v, f v

def shiftRate (v : Place K) (t : ℝ) : ℝ :=
  if v.IsInf then t / 2 else 0

/-- The direct sum rule on any smaller nonempty site set. -/
def Direct (v : Place K) (t : ℝ) (s : Finset Plane) (q : Slip K) : Prop :=
  ∀ u ⊆ s, u.Nonempty →
    ∀ {I X : Type} [Fintype I] [Finite X] [Nonempty X]
      (L : Layout Plane X), L.supp ⊆ u → ∀ x : I → X → K, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition u L x →
      OAI.NumberTheory.Transcendence.TensorRate.SoftEq (width u + shiftRate v t) (q.ρ L (∑ i, x i)) (fun i => q.ρ L (x i))

/-- Replace tensor-dependent suprema by expectation on
a fixed finite site set. -/
def Selected (B : ConicProfile K) (t : ℝ) (s : Finset Plane) : Prop :=
  ∃ μ : Place K → Measure (Slip K),
    (∀ v, IsProbabilityMeasure (μ v) ∧ (μ v).Regular ∧
      (∀ᵐ q ∂(μ v), q ∈ (μ v).support) ∧
      ∀ q ∈ (μ v).support, Admissible B v t s q ∧ Direct v t s q) ∧
    ∀ {X : Type} [Finite X] [Nonempty X]
      (L : Layout Plane X), L.supp ⊆ s → ∀ x, x ≠ 0 →
        ∀ k, HasLabels k (Raw.of L x).obj →
          let g (q : Slip K) := Real.log (q.ρ L x)
          let f (v : Place K) := v.weight * ((∫ q, g q ∂(μ v)) - B.log L x)
          (∀ v, Integrable g (μ v)) ∧ Summable f ∧ k * t / 2 * Real.log 2 ≤ ∑' v, f v

/-- A.11 and simultaneous selection, on every minimal price. -/
class Selection : Prop where
  exists_match {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (p : Price K Plane) (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p) :
    ∃ B, Matches p B
  selects {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (p : Price K Plane) (hp : OAI.NumberTheory.Transcendence.TensorRate.MinimalPrice p)
    (B : ConicProfile K) (h : Matches p B) {t : ℝ} (ht : 0 < t) :
    LabelsBound B t ∧ ∀ s, Selected B t s

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
