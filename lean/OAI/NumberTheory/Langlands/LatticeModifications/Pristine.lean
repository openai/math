module

public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
public import OAI.NumberTheory.Langlands.LatticeModifications.StampGeo
public import OAI.NumberTheory.Langlands.LatticeModifications.Sap
import OAI.NumberTheory.Langlands.LatticeModifications.Root
import OAI.NumberTheory.Langlands.LatticeModifications.PieceBranch
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-! The marker cover at the empty word. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch
open isoJet hiding pt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {a t : ℕ} {l : ℕ∞}
    (r : MarkRange ([] : List (Step n E)) a t l)

namespace Pristine

open Langlands

variable (p k n σ l) in
private def route : uAtlas p k σ ([] : List (Step n E)) l ⟶ sap p k n σ 0 l where
  app x := ⟨(x.clutch,(src ..).app x.clutch), Within.refl .., canCarry_src _, by
    rw [carry_src,x.finish,x.start]
    exact x.path.tgt_nil.trans x.src⟩
  naturality φ x := Subtype.ext (Prod.ext rfl ((src ..).naturality φ _))


variable [LangAPI k] [TargetLocal (k := k) FiniteMap]

variable (p k σ) in
lemma etale_zero (r : MarkRange ([] : List (Step n E)) 0 t l) :
    Etale (pieceProject p k σ ([] : List (Step n E)) 0 t l) := by
  apply (oak.ooze_geo p k n σ r.pos r.clutch).2.base (g := route ..) (a := root p k σ r)
  let m := root_pb p k σ r
  refine isPullback_of_app (Space.hom_ext fun A x => ?_) (fun _ _ _ => m.app_ext) ?_
  · let y := (root p k σ r ≫ oak.ooze ..).app x
    have e : y.val.1 = ((project ..).app x).clutch := m.w_app x
    exact Subtype.ext (Prod.ext e ((Within.zero.mp (sap.stays y).near).symm.trans (congrArg _ e)))
  · exact fun _ _ _ e => m.exists_app _ _ (congrArg (fun x => x.val.1) e)


variable [PostmarkAPI p k n E]

omit [LangAPI k] [TargetLocal (k := k) FiniteMap] in
lemma closed_mark (z : Postmark p k n σ a) : ClosedImm z.mark :=
  (PostmarkAPI.closed_peg _).comp bounded.closed

variable [MarkerAPI p k n E] [EtaleSourceAPI k]
include r

lemma etale_mark (z : Postmark p k n σ a) :
    Etale (project t l z.mark) := by
  have h := bounded.ι_mapsBounded.comp z.peg
  have b := (project_branch r h (closed_mark z)).finiteMap.representable
  refine zar_etale (MarkerAPI.atlas_cart h r le_top).flip b (returnLeg.lower_zar ..) ?_
  let r' := r.increase le_top
  obtain ⟨j,e⟩ := PostmarkAPI.exists_seal z
  let s := Postmark.std p k n σ 0
  have e' : z.mark ≫ marked.translate j⁻¹ [] = s.mark :=
    untranslate (by rw [Postmark.mark_std]; exact e.symm)
  obtain ⟨u,i,ru⟩ := j⁻¹.can_stamp t 0 ([] : List (Step n E))
  refine (project_branch r' h (closed_mark z)).finiteMap.representable.etale_descend
    (stamp_etale ru (bounded.ι_mapsBounded.comp s.peg) (closed_mark s) r' h (closed_mark z) i e')
    (stamp_surj_top h i e' r') ?_
  rw [stampOver_project]
  exact show Etale (map _ _ s.peg rfl ≫ pieceProject ..) from
    ((PostmarkAPI.open_peg _).etale.base (uBranch.pb_map ..).flip).comp (etale_zero p k σ ru)
omit r
variable (p k n E) in
theorem proof : Pristine p k n E where
  etale {σ a t l} r := by
    refine EtaleSourceAPI.local_of (MarkerAPI.piece_branch r).finiteMap.representable ?_
    intro x
    obtain ⟨z,hz⟩ := PostmarkAPI.cover σ a (ptMap (pb.snd ..) x)
    have b := (uBranch.pb_map (f := z.mark) (g := bounded.ι ..) t l z.peg rfl).flip
    exact ⟨_, _, (PostmarkAPI.open_peg _).etale.base b,
      by rw [b.flip.range_ptMap]; exact hz, etale_mark r z⟩

end Pristine
end OAI.NumberTheory.Langlands.LatticeModifications
