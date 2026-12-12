module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Grading
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning

/-!
# Weight grading explicitly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

private theorem weightGrading {E : Type*} [Field E] [Algebra E ℂ]
    (hb : HoffmanBasisOver E) (hs : HoffSpans E) : WeightGradingOver E := by
  obtain ⟨hi,ha,hw⟩ := hb
  have eq (n : ℕ) := (hw n).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [eq,← Submodule.span_iUnion,← Set.image_iUnion]
    rw [ha]; congr 1
    ext
    simp [Set.image]
  · intro n
    simp_rw [eq,← Submodule.span_iUnion,← Set.image_iUnion]
    apply hi.disjoint_span_image
    apply Set.disjoint_left.mpr
    intro w e
    simp [show weight w = n from e]
  · rw [hs.space]
    exact hs.one
  · intro n m x y
    rw [hs.space,hs.space,hs.space]
    exact hs.mul
  · intro n
    rw [eq]
    exact Module.Finite.span_of_finite E (Set.Finite.image _
      ((weight_le_finite n).subset (fun _ h => le_of_eq h)))

theorem WeightGrading.assemblyStep : ActorAssembly → HoffmanBasis → WeightGrading := by
  rintro ⟨_,_,_,_,⟨a⟩⟩ h
  exact ⟨weightGrading h.1 (a.kz.hoffSpans ℚ), weightGrading h.2 (a.kz.hoffSpans qbar)⟩

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
