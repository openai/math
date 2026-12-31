module

public import OAI.NumberTheory.Langlands.LatticeModifications.VelvetAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Grade
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Sheen
import OAI.NumberTheory.Langlands.AG.QC.PushComp
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-!
# Chern comparison on Velvet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG CategoryTheory

variable {k : Type} [CommRing k]

open QC Space FlagB

set_option backward.isDefEq.respectTransparency.types false in
private lemma grade_relace {m : ℕ} {w : Fin m → ℕ} {M N : QC (pt k)}
    (e : M ≅ N) {Y : Space k} (b : Y ⟶ FlagB M w) (c : Y ⟶ FlagB N w)
    (h : ∀ ⦃A⦄ (y : Y A), (c.app y).2 = relace e (b.app y).2) (i : Fin m) :
    Nonempty ((pull b).obj (Gr M w i) ≅ (pull c).obj (Gr N w i)) := by
  refine grade_match c i ((pull b).map (ι M w i.castSucc) ≫
    (pull (toPt Y)).map e.hom) ((pull b).map (q M w i)) ?_
    (fun _ y => surjective_q M w i (b.app y)) ?_
  · intro A y u
    rw [h, relace, FlagPoint.map_F, spanMap_eq_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩, rfl⟩
    · rintro ⟨⟨v,hv⟩,rfl⟩
      exact ⟨v,hv,rfl⟩
  · intro A y u
    rw [h, relace, FlagPoint.map_F, spanMap_eq_map]
    refine (q_zero i (b.app y) u).trans ⟨fun hu => ⟨_,hu,rfl⟩, ?_⟩
    rintro ⟨v,hv,eV⟩
    have := (appEquiv e ()).injective eV
    subst v; exact hv

lemma velvet_frame [IsLocalRing k] {M : QC (pt k)} {n : ℕ} (rank : M.HasRank n) :
    Nonempty (warpBundle k n ≅ M) := by
  have h : HasRank k ((evalPt k).obj M) (Nat.card (Fin n)) := by
    rw [Nat.card_fin]
    exact @rank (CommAlgCat.of k k) ()
  obtain ⟨b⟩ := h.local_basis
  exact ⟨(evalPt k).preimageIso b.equivFun.symm.toModuleIso⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
open QC Space FlagB

variable [ChernAPI k] (det : ∀ {X : Space k} {M : QC X} {r} (h : M.HasRank r),
    c1 h.det = chern M 1)
include det

private lemma legit_dress {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
    (M : E → QC (pt k)) (e : ∀ b, warpBundle k n ≅ M b) :
    a.LegitVelvet M (a.dressVelvet M e) := by
  refine ⟨a.dressVelvet_iso .., ?_⟩
  intro b i hi
  let f := a.toPatch k b ≫ (b.val.patchIso k).hom
  let g := a.dressVelvet M e ≫ a.tassel M b
  obtain ⟨u⟩ := grade_relace (e b.val.factor) f g (fun _ _ => rfl) i
  rw [← chern_pull (a.hasRank_strand ..).isBundle, a.ruff_edge k b i hi]
  have q : chern ((pull g).obj (Gr _ _ i)) 1 = c1 (a.velvetDet k b i) := by
    have r := hasRank_Gr (warpBundle k n) b.val.wt i
    change _ = c1 (r.det.pull f)
    rw [c1_pull, det, ← chern_pull r.isBundle,
      chern_iso (r.pull f).isBundle u]
  dsimp only
  split
  · exact q
  · rw [← sheen_cls, Line.cls_dual, map_neg, neg_neg, sheen_cls]
    exact q

theorem velvet_proof : Mosaic.VelvetAPI k where
  legit a M rank := ⟨_, legit_dress det a M fun b => (velvet_frame (rank b)).some⟩
  dress := legit_dress det

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
