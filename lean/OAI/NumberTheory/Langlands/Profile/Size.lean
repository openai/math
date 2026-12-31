module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-! ## Size of the set of profiles -/

public section

namespace OAI.NumberTheory.Langlands.Profile

open Cardinal MeasurableSpace

private theorem mcard (T : Type*) [MeasurableSpace T] [CountablyGenerated T] :
    #{ s : Set T | MeasurableSet s } ≤ 𝔠 := by
  have : Countable (countableGeneratingSet T) := countable_countableGeneratingSet
  rw [← generateFrom_countableGeneratingSet (α := T)]
  exact cardinal_measurableSet_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)

theorem card_le_continuum (G : Type*) [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] :
    #(Profile G) ≤ 𝔠 := by
  let graph : Profile G → {s : Set (TimeGroup G × ℝ) // MeasurableSet s} :=
    fun f => ⟨{p | p.2 = f p.1}, measurableSet_eq_fun measurable_snd
      (f.measurable.comp measurable_fst)⟩
  have hinj : Function.Injective graph := by
    intro f g h
    ext x
    have hm : (x,f x) ∈ (graph f).val := rfl
    rw [h] at hm
    exact hm
  exact (mk_le_of_injective hinj).trans (mcard _)

end OAI.NumberTheory.Langlands.Profile
