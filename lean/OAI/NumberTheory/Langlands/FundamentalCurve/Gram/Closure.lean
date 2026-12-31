module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Descent
import OAI.MeasureTheory.Langlands.BorelSections

/-!
# Closure of the Gram basis argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open MeasureTheory.Langlands

open Filter Set _root_.MeasureTheory

theorem frameAPI : FrameAPI := by
  apply frameAPI_of_selector
  intro X Y _ _ _ _ _ _ _ _ _ K hc hn f hf
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have : Nonempty K := hn.to_subtype
  have hc' : Continuous (fun x : K ↦ f x) := hf.comp continuous_subtype_val
  obtain ⟨s, hs, es⟩ := measurable_section hc'
  refine ⟨fun y ↦ s y, measurable_subtype_coe.comp hs, fun y ↦ (s y).prop, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact es ⟨x, hx⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
