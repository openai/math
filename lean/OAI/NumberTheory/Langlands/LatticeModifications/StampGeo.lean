module

public import OAI.NumberTheory.Langlands.LatticeModifications.StampUndo
public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PieceBranch
import OAI.NumberTheory.Langlands.LatticeModifications.Tube

/-! Geometric refinement through stamps. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {w : List (Step n E)}
    {a a' : ℕ} {l l' : ℕ∞}
    {A : CommAlgCat.{0} k} {X : Space k}
    {f g : X ⟶ marked p k σ w} {j : J p k n σ}


lemma bounded.closed : ClosedImm (bounded.ι p k σ w a) := marked.piece_closed

lemma bounded.closed_lift (hf : marked.MapsBounded f a) (cf : ClosedImm f) :
    ClosedImm (bounded.lift hf) :=
  .of_comp (by rw [bounded.lift_ι]; exact cf) bounded.closed.affine.separated

lemma zar_etale {Y U V : Space k} {i : X ⟶ Y} {j : U ⟶ V} {z : X ⟶ U} {q : Y ⟶ V}
    (sq : IsPullback z i j q) (hj : Representable j) (hq : ZarSurj q) (hi : Etale i) :
    Etale j := by
  refine TargetLocal.of_surj Etale hj.relZariski hq ?_
  exact hi.base (g := 𝟙 _) (.of_right (by rw [sq.lift_fst,Category.id_comp]; exact pb.isPullback ..)
    ((sq.lift_snd _ _ (pb.isPullback _ _).w).trans (Category.comp_id _).symm) sq)

namespace uBranch

open Langlands

variable {t t' : ℕ} [MarkerAPI p k n E]
    (r : MarkRange w a t l) (hf : marked.MapsBounded f a) (cf : ClosedImm f)
    (r' : MarkRange w a' t' l) (hg : marked.MapsBounded g a') (cg : ClosedImm g)
include r hf cf

lemma project_branch : Branch (project t l f) :=
  show Branch (map _ _ (bounded.lift hf) (bounded.lift_ι hf) ≫ pieceProject ..) from
    ((bounded.closed_lift hf cf).branch.base (pb_map ..).flip).comp (MarkerAPI.piece_branch r)

include r' hg cg
lemma stampOver_branch (s : j.Stamp t t') (e : g ≫ marked.translate j w = f) :
    Branch (stampOver (l := l) s e) :=
  .of_comp (by rw [stampOver_project]; exact project_branch r hf cf)
    (project_branch r' hg cg).finiteMap.affine.separated


omit r cf r' cg hf in
lemma stamp_surj_top (s : j.Stamp t t') (e : g ≫ marked.translate j w = f)
    (r' : MarkRange w a' t' ⊤) :
    Function.Surjective (ptMap (stampOver (l := ⊤) s e)) := by
  obtain ⟨u,ji,ru⟩ := j⁻¹.can_stamp t a' w
  intro x
  obtain ⟨y,hy⟩ := (MarkerAPI.refine hg ru r' (s.le.trans ji.le)).2.2 x
  exact ⟨ptMap (stampOver ji (untranslate e)) y,
    by rw [← ptMap_comp,stamp_undo _ _ _ _ (inv_mul_cancel _)]; exact hy⟩


variable [EtaleSourceAPI k]
omit r r' in
lemma stamp_etale_top (r : MarkRange w a t ⊤) (r' : MarkRange w a' t' ⊤)
    (s : j.Stamp t t') (e : g ≫ marked.translate j w = f) :
    Etale (stampOver (l := ⊤) s e) := by
  have b := stampOver_branch r hf cf r' hg cg s e
  obtain ⟨u,ji,ru⟩ := j⁻¹.can_stamp t a' w
  have h : Etale (stampOver (l := ⊤) ji (untranslate e) ≫ stampOver s e) := by
    rw [stamp_undo _ _ _ _ (inv_mul_cancel _)]
    exact (MarkerAPI.refine hg ru r' _).2.1
  exact b.finiteMap.representable.etale_descend
    (Diag.cancel Etale h b.diagonal.etale) (stamp_surj_top hf _ _ r) h

lemma stamp_etale (s : j.Stamp t t') (e : g ≫ marked.translate j w = f) :
    Etale (stampOver (l := l) s e) := by
  have H := (MarkerAPI.atlas_cart hg r' le_top).flip
  refine zar_etale (.of_bot (by rw [stampOver_project,stampOver_project]; exact (MarkerAPI.atlas_cart hf r le_top).flip)
      (lowerOver_stamp s e le_top) H)
    (stampOver_branch r hf cf r' hg cg s e).finiteMap.representable ?_
    (stamp_etale_top hf cf hg cg (r.increase le_top) (r'.increase le_top) s e)
  intro A x
  refine (returnLeg.lower_zar _ _ le_top ((project ..).app x)).mono ?_
  rintro B φ ⟨y,hy⟩
  obtain ⟨z,h,-⟩ := H.exists_app ((over ..).map φ x) y (by rw [hy, ← Hom.naturality])
  exact ⟨_,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
