module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.RestrictedProduct.Borel
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Restricted product measure (definitions)

Totalized definition via box characterizing property. Existence and uniqueness
under suitable hypotheses (countably many second-countable Borel spaces with
open restriction sets, σ-finite measure each, mass 1 on restriction sets cofinitely)
are proved separately. `ensureHaar` can be used to define Haar measures independently
of proofs of normalization.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open scoped _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*}
  [∀ i, TopologicalSpace (R i)] [∀ i, MeasurableSpace (R i)]
  (A : (i : ι) → Set (R i)) (μ : (i : ι) → Measure (R i))

/-- Characterizing property of the restricted product measure. -/
@[expose] def IsProductMeasure (ν : Measure (Πʳ i, [R i, A i])) : Prop :=
  ∀ (s : (i : ι) → Set (R i)), (∀ i, MeasurableSet (s i)) → (∀ᶠ i in cofinite, s i = A i) →
    ν {x | ∀ i, x i ∈ s i} = ∏' i, μ i (s i)

/-- Restricted product measure. -/
def measure : Measure (Πʳ i, [R i, A i]) := Classical.epsilon (IsProductMeasure A μ)

theorem isProductMeasure_of_exists (h : ∃ ν, IsProductMeasure A μ ν) :
    IsProductMeasure A μ (measure A μ) :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.RestrictedProduct

namespace OAI.NumberTheory.Langlands.MeasureTheory.Measure
open _root_.MeasureTheory.Measure
open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

open MeasureTheory.Langlands

open Classical in
/-- The same measure if Haar; otherwise some Haar measure if one exists. -/
@[to_additive /-- The same measure if Haar; otherwise some Haar measure if one exists. -/]
def ensureHaar (μ : Measure G) : Measure G :=
  if IsHaarMeasureForMapOrZero μ then μ else Classical.epsilon IsHaarMeasureForMapOrZero

@[to_additive] theorem ensureHaar_eq {μ : Measure G} (h : IsHaarMeasureForMapOrZero μ) :
    μ.ensureHaar = μ := by
  rw [ensureHaar, ite_eq_left h]

@[to_additive]
instance [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G]
    (μ : Measure G) : μ.ensureHaar.IsHaarMeasure := by
  unfold ensureHaar
  split
  · exact (‹IsHaarMeasureForMapOrZero μ›).haar
  · exact (Classical.epsilon_spec (p := IsHaarMeasureForMapOrZero)
      ⟨haar, inferInstance⟩).haar

end OAI.NumberTheory.Langlands.MeasureTheory.Measure
