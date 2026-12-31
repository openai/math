module

public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Comparing global and local prices
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

open MeasureTheory

variable {X K L : Type} [Field K] [Field L]

/-- Price laws inducing the given metric. -/
structure MetricLaw [PseudoMetricSpace X] (p : Price X K) (τ : Tariff K)
    : Prop extends Law p τ where
  gap_eq : ∀ x y, p.gap τ x y = dist x y

/-- The local majorizations, valid at every scalar, array and matrix.

The bound via the coefficient tensor expresses inheritance of uniform
increase bounds (for full input formats); it also works on sparse arrays.
-/
structure DominatedBy (q : Price X L) (H : Price X K)
    (f : K →+* L) (τ : Tariff L) : Prop where
  bound : ∀ {α} [Finite α] (A : Format X α) (t : α → K),
    q.eval A (f ∘ t) ≤ H.eval A t + τ.vec (f ∘ t)
  inherit_cost : ∀ {α β} [Finite α] [Finite β]
    (A : Format X α) (B : Format X β) (M : Matrix β α K),
    q.CostLE A B (M.map f)
      (H.eval (B.prod A) (fun i => M i.1 i.2) + τ.op (M.map f))

/-- Local price criteria used for the support. At infinite places (our
conclusions for these only apply in Euclidean geometry) we also prescribe
the widths on every finite set. At finite places we only ask for the
two-point gaps in case the set is not contained in an apartment. -/
structure Compares [PseudoMetricSpace X] (q : Price X L) (H : Price X K)
    (f : K →+* L) (τ : Tariff L) : Prop
    extends MetricLaw q τ, DominatedBy q H f τ where
  width_infinite : 0 < τ.side → ∀ s, q.width τ s = H.width .trivial s

/-- Gap from the upper bound for a nonzero tensor, divided by the scale.
This normalization means the total gap budget is the height. -/
def deficit (q : Price X L) (H : Price X K) (f : K →+* L) (τ : Tariff L)
    {α} [Finite α] (A : Format X α) (t : α → K) : ℝ :=
  ((H.eval A t).unbotD 0 + (τ.vec (f ∘ t)).unbotD 0 -
    (q.eval A (f ∘ t)).unbotD 0) / τ.scale

/-- Conditions throughout support, and the Radon condition. -/
structure LawCompares [PseudoMetricSpace X] (μ : ProbabilityMeasure (Price X L))
    (H : Price X K) (f : K →+* L) (τ : Tariff L) : Prop where
  innerRegular : μ.toMeasure.InnerRegular
  support : ∀ q ∈ μ.toMeasure.support, Compares q H f τ

/-- Invariance under the given transformations of space (e.g.
translations). -/
def Stationary (μ : ProbabilityMeasure (Price X K)) (action : Set (X → X)) : Prop :=
  ∀ g ∈ action, μ.toMeasure.map (fun p => p.along g) = μ.toMeasure

end OAI.NumberTheory.Langlands.Tensor.Price
