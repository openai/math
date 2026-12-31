module

public import OAI.NumberTheory.Langlands.Tensor.ResultsAdelic

/-!
# One sample at each prime

Consolidating P1 Corollary `tensor:joint`. Use the topology
of pointwise convergence, Radon probabilities on compact
subspaces of actual pairs. The inequality is expressed for
a number field of definition of the tensor; it holds for every
such choice (entries integral over ℤ). -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Langlands

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {X K A : Type} [PseudoMetricSpace X]
  [Field K] [NumberField K] [Field A] {p : Nat.Primes}

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

abbrev Cp (p : Nat.Primes) := ℂ_[p.val]

def unit (p) : Tariff (Cp p) := .ultra _ 1 zero_lt_one

/-- A pair (absolute value, price) realizable via Cp. -/
@[ext]
structure Pair (X A : Type) [PseudoMetricSpace X] [Field A] (p : Nat.Primes) where
  abv : A → ℝ
  price : Price X A
  realized : ∃ (f : A →+* Cp p) (q : Price X (Cp p)),
    q.MetricLaw (unit p) ∧ abv = (fun x => ‖f x‖) ∧ price = q.over f

def Pair.data (s : Pair X A p) := (s.abv,s.price)

instance : TopologicalSpace (Pair X A p) := .induced Pair.data inferInstance
instance : MeasurableSpace (Pair X A p) := borel _
instance : BorelSpace (Pair X A p) := ⟨rfl⟩

/-- Event that on K, the place is v. -/
def event (j : K →+* A) (v : FinPlace K) : Set (Pair X A p) :=
  {s | ∀ x, s.abv (j x) = v.toPlace.abv x}

variable {α : Type} [Finite α]

def ceilingArch (t : α → K) : ℝ :=
  ∑ v : InfinitePlace K, v.toPlace.weight * v.toPlace.logF t

variable [SMul ℝ X]

/-- Loss H−P at a given scale/specimen. -/
def loss (H : Price X A) (r : ℝ) (F : Format X α) (t : α → A)
    (s : Pair X A p) : ℝ :=
  (H.eval F t).unbotD 0 - ((s.price.rescale r).eval F t).unbotD 0

/-- Conditions on the marginal. -/
structure Local (μ : ProbabilityMeasure (Pair X A p)) : Prop where
  compact : CompactSpace (Pair X A p)
  radon : μ.toMeasure.Regular
  prices : ∀ s : Pair X A p,
    ∃ τ : Tariff A, τ.abs = s.abv ∧ τ.scale = 1 ∧ τ.side = 0 ∧ s.price.GaussianLaw τ ∧
      ∀ r (hr : 0 < r), (s.price.rescale r).GaussianLaw (τ.times r hr)
  induces : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A)
    (s : Pair X A p), ∃ v : FinPlace K, v.p = p ∧ s ∈ event j v
  distribution : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ v : FinPlace K, v.p = p →
    IsClopen (event j v : Set (Pair X A p)) ∧ μ.toMeasure.real (event j v) = v.toPlace.weight

structure Comparison (H : Price X A) (μ : ∀ p, ProbabilityMeasure (Pair X A p)) : Prop where
  locals : ∀ p, Local (μ p)
  bounds : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A)
    {α : Type} [Finite α] (F : Format X α) (t : α → K),
    t ≠ 0 → (∀ i, IsIntegral ℤ (j (t i))) →
    ∀ r, 0 < r →
    (∀ p, Integrable (loss H r F (j ∘ t)) (μ p).toMeasure ∧
      ∀ s ∈ (μ p).toMeasure.support,
        (s.price.rescale r).eval F (j ∘ t) ≤ H.eval F (j ∘ t)) ∧
    ∃ c ≤ r * ceilingArch t, HasSum (fun p => ∫ s, loss H r F (j ∘ t) s ∂(μ p).toMeasure) c

/-- Consolidated `tensor:joint`. -/
def Target : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (A : Type) [Field A] [CharZero A] [IsAlgClosure ℚ A],
    ∃ (H : Price X A) (μ : ∀ p, ProbabilityMeasure (Pair X A p)),
      H.GaussianLaw .trivial ∧ H.Homogeneous ∧ (∀ g ∈ translations X, H.along g = H) ∧
      Comparison H μ

end OAI.NumberTheory.Langlands.Tensor.Joint
