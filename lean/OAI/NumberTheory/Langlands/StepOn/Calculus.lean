module

public import OAI.NumberTheory.Langlands.StepFunctions
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Step functions are measurable and integrable
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {E : Type*} {s : Set ℝ} {f : ℝ → E}

lemma StepOn.exists_simpleFunc (h : StepOn f s) :
    ∃ g : SimpleFunc ℝ E, Step g ∧ EqOn g f s := by
  obtain ⟨c,hc,h⟩ := h
  have := hc.fintype
  let j (x : ℝ) (a : c) := if x ≤ a.val then true else false
  have hm : Measurable j := Measurable.of_eval fun _ =>
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  let r (b : c → Bool) := Classical.epsilon (fun x => x ∈ s ∧ j x = b)
  have hs : Step j := StepOn.pi fun a =>
    (Step.mem_Iic a.val).of_fiber (fun x _ y _ e => if_congr (Iff.of_eq e) rfl rfl)
  have hs' : Step (f ∘ r ∘ j) := hs.map (f ∘ r)
  refine ⟨⟨f ∘ r ∘ j, fun x => hm
    ((Set.to_countable ((f ∘ r) ⁻¹' {x})).measurableSet), hs'.finite_range⟩, hs', ?_⟩
  intro x hx
  have hr : r (j x) ∈ s ∧ j (r (j x)) = j x := Classical.epsilon_spec (p :=
    fun y => y ∈ s ∧ j y = j x) ⟨x,hx,rfl⟩
  refine h hr.1 hx fun a ha => ?_
  simpa [j] using congrFun hr.2 ⟨a,ha⟩

lemma StepOn.measurable [MeasurableSpace E] (h : Step f) : Measurable f := by
  obtain ⟨g,_,e⟩ := h.exists_simpleFunc
  rw [← show ⇑g = f from funext (fun x => e (mem_univ x))]
  exact g.measurable

lemma StepOn.stronglyMeasurable [TopologicalSpace E] (h : Step f) : StronglyMeasurable f := by
  obtain ⟨g,_,e⟩ := h.exists_simpleFunc
  rw [← show ⇑g = f from funext (fun x => e (mem_univ x))]
  exact g.stronglyMeasurable

variable {μ : Measure ℝ}

lemma StepOn.aestronglyMeasurable [TopologicalSpace E] (h : StepOn f s)
    (hs : MeasurableSet s) : AEStronglyMeasurable f (μ.restrict s) := by
  obtain ⟨g,_,e⟩ := h.exists_simpleFunc
  exact g.stronglyMeasurable.aestronglyMeasurable.congr
    ((ae_restrict_mem hs).mono fun _ hx => e hx)

variable [NormedAddCommGroup E]

lemma StepOn.integrableOn (h : StepOn f s) (hs : MeasurableSet s) (hμ : μ s < ⊤) :
    IntegrableOn f s μ := by
  obtain ⟨C,hC⟩ := (h.map norm).finite_image.bddAbove
  exact IntegrableOn.of_bound hμ (h.aestronglyMeasurable hs) C
    ((ae_restrict_mem hs).mono fun _ hx => hC ⟨_, hx, rfl⟩)

lemma StepOn.integrableOn_Ioc [IsLocallyFiniteMeasure μ] {a b : ℝ}
    (h : StepOn f (Ioc a b)) : IntegrableOn f (Ioc a b) μ :=
  h.integrableOn measurableSet_Ioc measure_Ioc_lt_top

end OAI.NumberTheory.Langlands
