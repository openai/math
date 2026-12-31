module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# Adelic Haar measure
-/

noncomputable section

public section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

@[expose] def IsProductHaar (μ : Measure (MGL n (Adele F))) : Prop :=
  Measure.IsHaarMeasure μ ∧
    ∀ s : (v : Place F) → Set (MGL n v.Comp), (∀ v, MeasurableSet (s v)) →
    (∀ᶠ v in cofinite, s v = (maxK n v.Comp : Set _)) →
    μ {g | ∀ v : Place F, eval v g ∈ s v} =
      ∏ᶠ v : Place F, localHaar n v.Comp (s v)

variable (n F)

open Classical in
/-- Product Haar measure; falls back to arbitrary Haar (later proved not to occur). -/
def adelHaar : Measure (MGL n (Adele F)) :=
  if h : ∃ μ : Measure (MGL n (Adele F)), IsProductHaar μ then h.choose
  else Measure.haar

instance : Measure.IsHaarMeasure (adelHaar n F) := by
  unfold adelHaar
  split
  · rename_i h; exact h.choose_spec.1
  · infer_instance

variable {n F}

lemma adelHaar_of_exists (h : ∃ μ : Measure (MGL n (Adele F)), IsProductHaar μ) :
    IsProductHaar (adelHaar n F) := by
  rw [adelHaar, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.MGL
