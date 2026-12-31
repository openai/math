module

public import OAI.NumberTheory.Langlands.Tensor.BasicAdelic
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Realizes.PlaceRealization

/-!
# Adelic comparison

Main tensor comparison API (Paper I, Section "Adelic comparison for
tensors"). We give a strengthened formulation.

* One geometric price on the algebraic closure of ℚ.
* Number field, places and embeddings arbitrary as in theorem.
* The local scales can be specified independently before obtaining the
  laws. As in the theorem the same sample works for all further (common)
  scale changes.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open MeasureTheory

variable {X K : Type} [PseudoMetricSpace X] [Field K] [NumberField K]

/-- Simultaneous laws, including the stationarity requirement (if any).
This expresses the bounds at one scale for each place. -/
structure Laws (H : Price X K) (action : Set (X → X)) {ι : Type} (v : ι → Place K)
    {L : ι → Type} [∀ i, Field (L i)] (f : ∀ i, K →+* L i)
    (τ : ∀ i, Tariff (L i)) (μ : ∀ i, ProbabilityMeasure (Price X (L i))) : Prop where
  localLaw : ∀ i, Price.LawCompares (μ i) H (f i) (τ i)
  stationary : ∀ i, Price.Stationary (μ i) action
  budget : H.Budget v f τ μ

/-- Conditions on our single price on the algebraic closure. -/
structure Price.IsAdelic {A : Type} [Field A] [SMul ℝ X] (H : Price X A) (s : Scope)
    (action : Set (X → X)) : Prop extends MetricLaw H .trivial where
  homogeneous : H.Homogeneous
  invariant : ∀ g ∈ action, H.along g = H
  laws : ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ {ι : Type} (v : ι → Place K), Function.Injective v → (∀ i, s.includes (v i)) →
    ∀ {L : ι → Type} [∀ i, Field (L i)] (f : ∀ i, K →+* L i) (τ : ∀ i, Tariff (L i)),
      (∀ i, (τ i).Realizes (v i) (f i)) →
      ∃ μ, Laws (H.over j) action v f τ μ

/-- Conclusion for spaces and place types with adelic comparison. -/
def Adelic (X : Type) [PseudoMetricSpace X] [SMul ℝ X] (s : Scope)
    (action : Set (X → X)) : Prop :=
  ∀ (A : Type) [Field A] [CharZero A] [IsAlgClosure ℚ A],
    ∃ H : Price X A, H.IsAdelic s action

def translations (X : Type) [Add X] : Set (X → X) :=
  Set.range fun a => (· + a)

/-- Adelic comparison theorem on Euclidean spaces. -/
def EuclideanAdelic : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X],
    Adelic X .all (translations X)

end OAI.NumberTheory.Langlands.Tensor
