module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Special fibre of layer -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Ground

variable (G : Ground) [ChartedAPI G.k]

lemma mirror (h : PerfectQP G.line) : ClosedImm G.origin :=
  have := h.qcSepScheme
  .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated

lemma open_generic (h : PerfectQP G.line) : IsOpen G.generic :=
  (G.mirror h).universallyClosed.isClosedMap.isClosed_range.isOpen_compl

end Ground

variable {R : Roster} {S : Shape R}

namespace Layer

open Langlands

variable (O : Layer S)

lemma sp_origin : IsPullback (toPt O.sp) O.spIncl R.origin O.t :=
  isPullback_of_app (hom_ext fun _ x => x.2.symm) (fun _ _ _ _ h => Subtype.ext h)
    (fun _ _ _ h => ⟨⟨_,h.symm⟩,rfl,rfl⟩)

lemma sp_closed [ChartedAPI R.k] (h : PerfectQP R.line) : ClosedImm O.spIncl :=
  (R.mirror h).base O.sp_origin

lemma sp_range : Set.range (ptMap O.spIncl) = O.genericᶜ :=
  (O.sp_origin.flip.range_ptMap).trans (by simp [generic,Ground.generic])

def floor : S.atlas O.level ⟶ R.line ×ₛ S.atlas O.level :=
  prod.lift (toPt _ ≫ R.origin) (𝟙 _)


lemma sp_floor : IsPullback O.spIncl O.spBase O.forget O.floor :=
  isPullback_of_app (hom_ext fun _ x => Prod.ext x.2 rfl) (fun _ _ _ h _ => Subtype.ext h)
    (fun _ _ _ h => ⟨⟨_,congrArg Prod.fst h⟩,rfl,congrArg Prod.snd h⟩)

end Layer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
