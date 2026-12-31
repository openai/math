module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Index
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-!
# Random thermal prices

A thermal input has nonarchimedean prices for tensors placed in `Space`,
for every experimental index. It may involve an auxiliary finite
random variable `tag`. (Example: finitely many different embeddings
into the same coefficient field.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor MeasureTheory

structure Thermal (K : Type) [Field K] where
  Tag : Type
  [finite : Finite Tag]
  Sample : Index → Type
  [meas : ∀ i, MeasurableSpace (Sample i)]
  μ : ∀ i, Measure (Sample i)
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  tag : ∀ i, Sample i → Tag
  measurable_tag : ∀ i t, MeasurableSet {x | tag i x = t}
  τ : ∀ i, Sample i → Tariff K
  p : ∀ i, Sample i → Price Space K
  measurable_p : ∀ i, Measurable (p i)
  side : ∀ i x, (τ i x).side = 0
  law : ∀ i x, (p i x).MetricLaw (τ i x)

namespace Thermal

attribute [instance] finite meas prob

variable {K : Type} [Field K] (T : Thermal K)

instance (i : Index) : Nonempty (T.Sample i) :=
  (T.μ i).nonempty_of_neZero

/-- Deterministic. -/
def Single : Prop := ∀ i, Subsingleton (T.Sample i)

structure Homogeneous : Prop where
  trivial : ∀ i x, T.τ i x = .trivial
  homog : ∀ i x, (T.p i x).Homogeneous

variable {p : Price Space K}

/-- A deterministic, geometric price. -/
def generic (h : p.MetricLaw .trivial) : Thermal K where
  Tag := Unit
  Sample _ := Unit
  μ _ := Measure.dirac ()
  tag _ _ := ()
  measurable_tag _ _ := .of_discrete
  τ _ _ := .trivial
  p _ _ := p
  measurable_p _ := measurable_const
  side _ _ := rfl
  law _ _ := h

theorem generic_single (h : p.MetricLaw .trivial) : (generic h).Single :=
  fun _ => inferInstanceAs (Subsingleton Unit)

theorem generic_homogeneous (h : p.MetricLaw .trivial) (hp : p.Homogeneous) :
    (generic h).Homogeneous :=
  ⟨fun _ _ => rfl, fun _ _ => hp⟩

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
