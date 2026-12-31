module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.DGSeq
import OAI.NumberTheory.Langlands.Price.SeqMap

/-!
# Bridge for enhanced completeness

Package the equivalence from SeqConv and SeqMap. A cocone to
an apex is represented as a diagram morphism to an essentially
constant diagram. IsColim tests all such targets.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open DG Filter Topology CategoryTheory

variable {D : DGCat.{0}} [Stable D] (P : Price D.triCat)

structure SummitComplete : Prop where
  direct (X : Diag seq D) : P.DirectSummit X.ob X.step →
    ∃ Y, ∃ f : X ⟶ Y, seq.IsColim f ∧
      Tendsto (fun n : ℕ => P.cost (atV f n)) atTop (𝓝 0)
  inverse (X : Diag twr D) : P.InverseSummit X.ob X.back →
    ∃ Y, ∃ f : Y ⟶ X, twr.IsLim f ∧
      Tendsto (fun n : ℕ => P.cost (atV f n)) atTop (𝓝 0)

lemma summitComplete_iff : P.SummitComplete ↔ P.Complete := by
  constructor
  · intro h
    refine ⟨directComplete_iff_seq.mpr (fun X hx => ?_),
      inverseComplete_iff_twr.mpr (fun X hx => ?_)⟩
    · obtain ⟨Y,f,k,t⟩ := h.direct X hx
      exact ⟨Y,f,k.isConst,hx.bounded,t⟩
    · obtain ⟨Y,f,k,t⟩ := h.inverse X hx
      exact ⟨Y,f,k.isConst,hx.bounded,t⟩
  · intro h
    refine ⟨fun X hx => ?_, fun X hx => ?_⟩
    · obtain ⟨Y,f,k⟩ := h.directComplete.seqConv hx
      exact ⟨Y,f,k.isColim h.directComplete,k.error⟩
    · obtain ⟨Y,f,k⟩ := h.inverseComplete.twrConv hx
      exact ⟨Y,f,k.isLim h.inverseComplete,k.error⟩

end OAI.NumberTheory.Langlands.Price
