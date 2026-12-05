module

public import OAI.Yamabe.Sobolev.HilbertSections
public import OAI.Analysis.Hilbert.Hilbertizable

namespace OAI

/-! RK constructions using Hilbertizable spaces. -/

public noncomputable section

namespace Yamabe.Sobolev

open Analysis.Hilbert

variable {X E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Hilbertizable P] [CompleteSpace P]

lemma HasHilbertTopology.of_hilbertizable {p : (X → E) → Prop}
    (ev : X → P →L[ℝ] E)
    (hp : ∀ f, p f ↔ ∃ a, ∀ x, ev x a = f x) :
    HasHilbertTopology p := by
  obtain ⟨H, _hG, _hI, ⟨e⟩⟩ := Hilbertizable.exists_equiv P
  let := Hilbertizable.completeSpace_codomain e
  exact of_range H (fun x => (ev x).comp e.symm.toContinuousLinearMap)
    fun f => (hp f).trans e.symm.surjective.exists

lemma split_hilbertizable [CompleteSpace E]
    (f : P →L[ℝ] E) (hf : Function.Surjective f) :
    ∃ g : E →L[ℝ] P, Function.RightInverse g f := by
  obtain ⟨H, _hG, _hI, ⟨e⟩⟩ := Hilbertizable.exists_equiv P
  let := Hilbertizable.completeSpace_codomain e
  obtain ⟨g, hg⟩ := split_hilbert (f.comp e.symm.toContinuousLinearMap) (hf.comp e.symm.surjective)
  exact ⟨e.symm.toContinuousLinearMap.comp g, hg⟩

end Yamabe.Sobolev

end

end OAI
