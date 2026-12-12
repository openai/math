module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality

/-!
# Varying the field

The assertion handles an arbitrary exhaustion, arbitrary number-field
prices at every stage, and arbitrary ultralimit. The limiting local laws
are sampled with embeddings; we may sample them using a kernel given
the embedding. This includes a *joint* limit assertion: arbitrary finite
lists of tests of the prices and embeddings (for the same charge and
column). The kernel also carries support-wise conclusions via
`Kind` and the definition of the type of thermal prices.

We always include both orientations. One can test in particular with
an orientation cut-off (conditioning).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

/-- Sequence of number fields. -/
structure Fields where
  K : ℕ → IntermediateField ℚ qbar
  finite (n) : FiniteDimensional ℚ (K n)

variable (F : Fields)

instance Fields.number (n) : NumberField (F.K n) :=
  letI := F.finite n
  .mk

open Classical in
/-- At stages containing x, its representative. -/
def Fields.rep (n : ℕ) (x : qbar) : F.K n :=
  if h : x ∈ F.K n then ⟨x,h⟩ else 0

def Exhausts : Prop :=
  ∀ x : qbar, ∀ᶠ n in atTop, x ∈ F.K n

def BenchLimit (U : Ultrafilter ℕ) (b : ∀ n, ConicProfile (F.K n)) (B : ConicProfile qbar) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → qbar),
    Tendsto (fun n => (b n).log L (F.rep n ∘ x)) U (𝓝 (B.log L x))

/-- Finite test of an embedding and a list of prices.
The embedding can be tested at finitely many coefficients; test function
continuous in the price variables. Nonzero tensors as usual for logs
(zero tensor allowed with dummy value 0). -/
structure Probe (v : RPlace) where
  I : Type
  J : Type
  [priceList : Finite I]
  [coeffList : Finite J]
  X : I → Type
  [finite (i : I) : Finite (X i)]
  [nonempty (i : I) : Nonempty (X i)]
  layout (i : I) : Layout Plane (X i)
  tensor (i : I) : X i → qbar
  coeff : J → qbar
  test : (J → completedAt v) → (I → ℝ) → ℝ
  cont (y) : Continuous (test y)

attribute [instance] Probe.priceList Probe.coeffList Probe.finite Probe.nonempty

open scoped BigOperators

def Probe.stage {v : RPlace} (q : Probe v) {n} {b : ConicProfile (F.K n)} {t}
    (D : Portion b t) : ℝ :=
  match v with
  | none =>
    𝔼 σ, ∫ P, q.test (σ ∘ F.rep n ∘ q.coeff)
      (fun i => Thermal.log P (q.layout i) (σ ∘ F.rep n ∘ q.tensor i)) ∂(D.law σ)
  | some p =>
    𝔼 σ, letI := coldNorm p σ
      ∫ P, q.test (σ ∘ F.rep n ∘ q.coeff)
        (fun i => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P (q.layout i) (F.rep n ∘ q.tensor i)) ∂(D.finiteAt p σ).law

def Probe.eval {v : RPlace} (q : Probe v) {t : ℝ}
    (d : (qbar →+* completedAt v) × Warm v t) : ℝ :=
  q.test (d.1 ∘ q.coeff) (fun i => d.2.log (q.layout i) (d.1 ∘ q.tensor i))

def Probe.cloud {v : RPlace} (q : Probe v) {B : ConicProfile qbar} {t}
    (D : Sheet B Set.univ t) : ℝ :=
  ∫ d, q.eval d ∂(D.joint v trivial)

/-- There is an increasing exhaustion (over a given finite set), with prices.
Moreover, for *any* exhaustion
and prices one can take limits retaining the full price, support and bridge
conclusions. -/
def CompatibleLocalPrices : Prop :=
  (∀ s : Set qbar, s.Finite → ∃ F : Fields, Monotone F.K ∧ Exhausts F ∧
    ∀ n, s ⊆ F.K n ∧ Nonempty (Prices (F.K n))) ∧
  (∀ (F : Fields), Exhausts F → ∀ (P : ∀ n, Prices (F.K n)) (U : Ultrafilter ℕ),
    (U : Filter ℕ) ≤ atTop →
      ∃ R : Roof qbar Set.univ, BenchLimit F U (fun n => (P n).bench) R.bench ∧
        ∀ (t : ℝ) (ht : 0 < t) (v) (q : Probe v),
          Tendsto (fun n => q.stage F ((P n).portion t ht)) U (𝓝 (q.cloud (R.sheet t ht))))

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
