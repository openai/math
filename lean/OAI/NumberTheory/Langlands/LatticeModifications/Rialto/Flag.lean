module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Grade

import OAI.NumberTheory.Langlands.GrassDuality
import OAI.NumberTheory.Langlands.AG.QC.Determinant

/-!
# Flags of mosaic blocks are Palaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]
open Space QC

variable {X : Space k} {d r : ℕ}

private lemma iso_zero (M : QC X) : IsIso (Grass.π M 0) := by
  rw [Space.isIso_iff_bijective]
  intro A
  have key {x : X A} (q : QuotientPoint A (M.obj x) 0) : q.kernel = ⊤ := by
    have := q.hasRank.subsingleton
    exact Submodule.Quotient.subsingleton_iff.mp this
  constructor
  · rintro ⟨x,p⟩ ⟨y,q⟩ (rfl : x = y)
    have : p = q := QuotientPoint.ext ((key p).trans (key q).symm)
    subst this
    rfl
  · exact fun x => ⟨⟨x, ⊤, hasRank_quot_top ..⟩, rfl⟩

private lemma iso_full (M : QC X) (h : M.HasRank r) : IsIso (Grass.π M r) := by
  let E : Bund X := ⟨M, h.isBundle⟩
  let := iso_zero (QC.dual E)
  change IsIso (Grass.π E.obj r)
  rw [← Grass.duality_hom_π (s := 0) E h]
  infer_instance

private lemma palace_line (M : QC X) (h : M.HasRank (r+1))
    (S) (base : Palace X d (Pic.pull (Grass.π M 1) ⁻¹' S))
    (line : (Grass.hasRank_Q M 1).det.cls ∈ S) :
    Palace (ProjB M) (d+r) S := by
  refine .step M h base 0 ?_
  rw [map_zero, add_zero,
    ← Line.cls_eq (L := (Grass.hasRank_Q M 1).det) (M := ProjB.O1 M) (exteriorOne (Grass.Q M 1))]
  exact line

private lemma palace_dual (E : Bund X) (h : E.obj.HasRank (r+1))
    (S) (base : Palace X d (Pic.pull (Grass.π E.obj r) ⁻¹' S))
    (line : (Grass.hasRank_Q E.obj r).det.cls ∈ S) :
    Palace (Grass E.obj r) (d+r) S := by
  let hk : (Grass.K E.obj r).HasRank 1 := by simpa using Grass.hasRank_K r h
  let h' : E.obj.HasRank (1+r) := by rwa [add_comm]
  let L : Line (Grass E.obj r) := ⟨_,hk⟩
  let seq : RankedSES 1 r (Grass.ι E.obj r) (Grass.q E.obj r) :=
    fun _ x => ⟨hk x, Grass.hasRank_Q E.obj r x, Grass.exact_ι_q x,
      Grass.injective_ι x, Grass.surjective_q_app x⟩
  have add : hk.det.cls + (Grass.hasRank_Q E.obj r).det.cls =
      Pic.pull (Grass.π E.obj r) h'.det.cls :=
    Line.cls_eq (L := hk.det.mul _) (M := h'.det.pull _) seq.det
  have pull : Pic.pull (Grass.duality E h).hom (ProjB.O1 (QC.dual E)).cls = L.dual.cls :=
    Line.cls_eq (Grass.dualityQuotient E h)
  refine .iso (Grass.duality E h) (.step (QC.dual E) h.dual ?_ h'.det.cls ?_)
  · refine base.mono (fun x hx => ?_)
    change Pic.pull _ (Pic.pull _ _) ∈ S
    rw [← Pic.pull_comp, Grass.duality_hom_π]
    exact hx
  · change Pic.pull _ _ ∈ S
    rw [map_add, pull, ← Pic.pull_comp, Grass.duality_hom_π, ← add]
    rw [Line.cls_dual, Line.cls_eq (L := hk.det) (M := L) (exteriorOne _), neg_add_cancel_left]
    exact line

lemma palace_grass (s : ℕ) {M : QC X} (h : M.HasRank (r+s)) (small : min r s ≤ 1)
    (S) (base : Palace X d (Pic.pull (Grass.π M r) ⁻¹' S))
    (line : 0 < r → (Grass.hasRank_Q M r).det.cls ∈ S) :
    Palace (Grass M r) (d + r*s) S := by
  rcases (show r = 0 ∨ s = 0 ∨ r = 1 ∨ (s = 1 ∧ 0 < r) by omega) with
    rfl|rfl|rfl|⟨rfl,hr⟩
  · let := iso_zero M
    rw [zero_mul, add_zero]
    exact .iso (asIso (Grass.π M 0)) base
  · let := iso_full M h
    rw [mul_zero, add_zero]
    exact .iso (asIso (Grass.π M r)) base
  · rw [one_mul]; exact palace_line M (by rwa [add_comm]) S base (line (by decide))
  · rw [mul_one]
    exact palace_dual ⟨M,h.isBundle⟩ h S base (line hr)

lemma det_cls_pull {Y : Space k} {M : QC X} {N : QC Y} (f : X ⟶ Y)
    (h : M.HasRank r) (h' : N.HasRank r)
    (e : Nonempty (M ≅ (pull f).obj N)) : h.det.cls = Pic.pull f h'.det.cls :=
  Line.cls_eq ((exteriorFunctor X r).mapIso e.some)

open FlagShape FlagB

lemma palace_flag {m : ℕ} (w : Fin m → ℕ) {M : QC X} (h : M.HasRank (∑ i, w i))
    (small : ∀ i, w i ≤ 1 ∨ ∑ j, w j ≤ w i + 1)
    (S) (base : Palace X d (Pic.pull (FlagB.π M w) ⁻¹' S))
    (line : ∀ i, 0 < w i → (hasRank_Gr M w i).det.cls ∈ S) :
    Palace (FlagB M w) (d + dim w) S := by
  induction m generalizing X d with
  | zero =>
    rw [dim_nil, add_zero]
    let := FlagB.nil M w (by simpa using h)
    exact .iso (asIso (FlagB.π M w)) base
  | succ m ih =>
    rw [dim_succ, ← add_assoc]
    have wt : ∀ i, w i ≤ 1 ∨ w 0 + (∑ j, Fin.tail w j) ≤ w i + 1 := by
      rwa [← sum_tail]
    have sm : ∀ i, Fin.tail w i ≤ 1 ∨ (∑ j, Fin.tail w j) ≤ Fin.tail w i + 1 :=
      fun i => (wt i.succ).imp id fun e => le_trans (Nat.le_add_left ..) e
    refine .iso (asIso (cons M w)).symm (ih _ (hasRank_K _ _ h) sm _ ?_ ?_)
    · refine palace_grass _ (by rwa [← sum_tail]) (by have := wt 0; omega) _ ?_ ?_
      · refine base.mono (fun x hx => ?_)
        change Pic.pull (inv (cons M w)) (Pic.pull _ (Pic.pull _ x)) ∈ S
        rw [← Pic.pull_comp (FlagB.π _ _) _, ← cons_π, ← Pic.pull_comp, IsIso.inv_hom_id_assoc]
        exact hx
      · intro pos
        have e :
            Pic.pull (tailProj M w) (Grass.hasRank_Q M (w 0)).det.cls =
              Pic.pull (cons M w) (hasRank_Gr M w 0).det.cls :=
          det_cls_pull _ ((Grass.hasRank_Q ..).pull _) _ (grade_cons_zero M w)
        change Pic.pull (inv (cons M w)) (Pic.pull (tailProj M w) _) ∈ S
        rw [e, ← Pic.pull_comp, IsIso.inv_hom_id, Pic.pull_id]
        exact line 0 pos
    · intro i pos
      change Pic.pull (inv (cons M w)) _ ∈ S
      rw [det_cls_pull (cons M w) (hasRank_Gr _ _ i) (hasRank_Gr M w i.succ)
          (grade_cons_succ M w i),
        ← Pic.pull_comp, IsIso.inv_hom_id, Pic.pull_id]
      exact line _ pos

variable {n : ℕ} {E : Type} {w : List (Step n E)}

lemma velvet_palace (a : Mosaic w) (k : Type) [CommRing k] :
    Palace (a.velvet k) a.dim (picSpan (a.ruff k)) := by
  refine velvet_palace_of_patches a (fun b => ?_)
  refine .iso (b.val.patchIso k) (.congr_dim (zero_add _) (palace_flag _ ?_ ?_ _
    (.start _) ?_))
  · rw [a.total _ b.property]
    exact rank_warpBundle ..
  · intro i
    rw [a.total _ b.property, Polygon.wt, Polygon.step_rank, a.rank]
    split_ifs <;> omega
  · intro i pos
    change PicGenerated _ (Pic.pull _ _)
    rw [Pic.pull_cls]
    exact PicGenerated.line (L := fun j : {j // 0 < b.val.wt j} => b.val.patchDet k j.val)
      ⟨i,pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
