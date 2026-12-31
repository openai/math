module

public import OAI.NumberTheory.Langlands.StepRegular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A.e. to pointwise for step functions
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands


namespace StepOn

variable {α : Type*} {a b : ℝ} {f g : ℝ → α}

lemma of_ae_Ioc (hf : StepOn f (Ioc a b)) {P : α → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), P (f x)) :
    ∀ x ∈ Ioc a b, P (f x) := by
  intro x hx
  obtain ⟨c, hc, e⟩ := hf.left_const hx
  let I := Ioc (max a c) x
  have sub : I ⊆ Ioc a b := Ioc_subset_Ioc (le_max_left _ _) hx.2
  have : NeZero (volume.restrict I) := ⟨by simp [I, hc, hx.1]⟩
  obtain ⟨y, hy, hPy⟩ := ((ae_restrict_mem measurableSet_Ioc).and
    (ae_restrict_of_ae_restrict_of_subset sub h)).exists
  rwa [← e y ⟨⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩, sub hy⟩]

lemma eqOn_of_ae_Ioc (hf : StepOn f (Ioc a b)) (hg : StepOn g (Ioc a b))
    (h : f =ᵐ[volume.restrict (Ioc a b)] g) :
    EqOn f g (Ioc a b) :=
  fun _ hx ↦ (hf.pair hg).of_ae_Ioc (P := fun z ↦ z.1 = z.2) h _ hx

lemma of_ae (hf : Step f) {P : α → Prop} (h : ∀ᵐ x ∂volume, P (f x)) :
    ∀ x, P (f x) := by
  intro x
  obtain ⟨c, hc⟩ := exists_lt x
  exact (hf.stepOn (s := Ioc c x)).of_ae_Ioc (ae_restrict_of_ae h) x ⟨hc, le_rfl⟩

lemma eq_of_ae (hf : Step f) (hg : Step g) (h : f =ᵐ[volume] g) :
    f = g :=
  funext ((hf.pair hg).of_ae (P := fun z ↦ z.1 = z.2) h)

end StepOn

end OAI.NumberTheory.Langlands
