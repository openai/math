module

public import OAI.NumberTheory.Transcendence.Exponential.Plus.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Normalization
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Intersection

/-! # Plus systems: basic identifications -/

public section

namespace OAI.NumberTheory.Transcendence

open Groups RSys Pred

lemma MixedTate.Old_periodField :
    Old.periodField = F1 ⊔ IsMixedTate.periodField := by
  rw [Old, periodField_generate, periodField_sup]

namespace Exponential

open MixedTate Modular

lemma plus_compare [Packets] {c c' : Choice}
    (h : c.Good) (h' : c'.Good) (s : c.S ⊆ c'.S) :
    Plus c ≤ Plus c' := by
  apply adjoin_le (Plus.tensorClosed _) (Plus.old _)
  intro i
  let j : c'.S := ⟨i.val, s i.property⟩
  obtain ⟨f, hf⟩ := Packets.compare (h i) (h' j)
  exact (Plus.tensorClosed _).subquotient (Plus.packet _ j)
    (.of_mono hf (minj_gl _))

lemma plus_module_one [Packets] (im : NOneImage)
    {O : Orbit} {m : ℕ} {p : Packet O m} (h : p.Good) :
    IsOneMotivic p.V := by
  obtain ⟨L⟩ := h.lift
  rw [← im]
  exact ⟨_, L.old, L.hodge⟩

lemma plus_field_le_iff {c : Choice} {F : IntermediateField qbar ℂ} :
    (Plus c).periodField ≤ F ↔
      Old.periodField ≤ F ∧ ∀ i, matrixField qbar (c.pkt i).E.P ≤ F := by
  rw [Plus, Adjoin, periodField_generate, periodField_sup, sup_le_iff]
  refine and_congr_right fun _ => ?_
  rw [periodField_le_iff]
  exact ⟨fun h i => h (.of i), by rintro h _ _ _ _ ⟨i⟩; exact h i⟩

lemma plus_field [Packets] (im : NOneImage) (mt : IsMixedTate hTate)
    {c : Choice} (h : c.Good) :
    (Plus c).periodField =
      (F1 ⊔ IsMixedTate.periodField).adjoinSet (Set.range c.coords) := by
  rw [← Old_periodField]
  apply eq_of_forall_ge_iff
  intro F
  rw [plus_field_le_iff, IntermediateField.adjoinSet_le_iff, Set.range_subset_iff]
  refine and_congr_right fun hf => ?_
  have ht : Old hTate := Old.tate _ _ _ _ mt
  have tau : Modular.tau ∈ F := hf (mem_periodField ht () ())
  exact (c.coords_mem_iff tau (fun i =>
    (matrixField_le_periodField (Old.one _ _ _ _ (plus_module_one im (h i)))).trans hf)).symm

lemma plusFacts [Packets] [Consequences] (im : NOneImage) (mt : IsMixedTate hTate)
    (og : OneGeometric) (tg : IsMixedTate ≤ MumfordTate.HGeometric)
    (short : ShortF1)
    (shortT : IsMixedTate.periodField ≤ tateShapedField MumfordTate.HGeometric)
    (joint : F1 ⊔ IsMixedTate.periodField ≤ Curves.periodField) : PlusFacts where
  geometric h := adjoin_le (tensorClosed_generate _)
    (generate_le (sup_le og tg) (tensorClosed_generate _)) h
  field := plus_field im mt
  curves h := by
    rw [plus_field_le_iff, Old_periodField]
    exact ⟨joint, fun i => Consequences.curve (h i)⟩
  compare := plus_compare
  base := by
    rw [Old_periodField]
    exact sup_le_sup short shortT
  module_one := plus_module_one im

end Exponential

end OAI.NumberTheory.Transcendence
