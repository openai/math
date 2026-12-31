module

public import OAI.NumberTheory.Langlands.LatticeModifications.Marker
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Palace products, finite products, Pic-generation helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory

variable {k : Type} [CommRing k]

open Space

variable {X Y Z : Space k} {d e : ℕ}

lemma PicGenerated.neg {ι : Type*} {L : ι → QC.Line X} {x : Pic X}
    (h : PicGenerated L x) : PicGenerated L (-x) :=
  .root (-1) (by decide) (by simpa)

lemma PicGenerated.zsmul {ι : Type*} {L : ι → QC.Line X} {x : Pic X}
    (h : PicGenerated L x) (n : ℤ) : PicGenerated L (n • x) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul]; exact .zero
  | succ n ih => rw [add_smul, one_smul]; exact .add ih h
  | pred n ih => rw [sub_smul, one_smul]; exact .add ih h.neg

lemma Palace.transfer {S T} (e : Y ≅ X)
    (h : Palace X d S) (g : Set.MapsTo (Pic.pull e.hom) S T) :
    Palace Y d T :=
  .iso e (h.mono g)

def rightPt (X : Space k) : X ×ₛ pt k ≅ X where
  hom := prod.fst
  inv := prod.lift (𝟙 _) (toPt _)
  hom_inv_id := rfl
  inv_hom_id := rfl

def rightMap (X : Space k) (e : Y ≅ Z) : X ×ₛ Y ≅ X ×ₛ Z where
  hom := prod.map (𝟙 _) e.hom
  inv := prod.map (𝟙 _) e.inv
  hom_inv_id := by
    ext A x
    exact Prod.ext rfl (congrArg (fun f => Space.Hom.app f x.2) e.hom_inv_id)
  inv_hom_id := by
    ext A x
    exact Prod.ext rfl (congrArg (fun f => Space.Hom.app f x.2) e.inv_hom_id)

abbrev rightBundle (X : Space k) (M : QC Y) : QC (X ×ₛ Y) :=
  (QC.pull prod.snd).obj M

def rightPB (X : Space k) (M : QC Y) :
    X ×ₛ ProjB M ≅ ProjB (rightBundle X M) where
  hom :=
    { app := fun x => ⟨(x.1, x.2.base), x.2.pt⟩
      naturality := fun _ _ => rfl }
  inv :=
    { app := fun x => (x.base.1, ⟨x.base.2, x.pt⟩)
      naturality := fun _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma Palace.product {S T U} (h : Palace X d S) (g : Palace Y e T)
    (left : Set.MapsTo (Pic.pull prod.fst) S U)
    (right : Set.MapsTo (Pic.pull prod.snd) T U) :
    Palace (X ×ₛ Y) (d + e) U := by
  induction g with
  | start => exact Palace.transfer (rightPt X) h left
  | iso e _ ih =>
    refine .iso (rightMap X e) (ih (fun x hx => ?_) (fun y hy => ?_))
    · change Pic.pull _ (Pic.pull _ _) ∈ U
      rw [← Pic.pull_comp]
      exact left hx
    · change Pic.pull _ (Pic.pull _ _) ∈ U
      rw [← Pic.pull_comp]
      exact (Pic.pull_comp prod.snd e.hom y).symm ▸ right hy
  | step M rank _ t line ih =>
    rw [← add_assoc]
    refine .iso (rightPB X M) (.step _ (rank.pull prod.snd)
      (ih (fun x hx => ?_) (fun y hy => ?_)) (Pic.pull prod.snd t) ?_)
    · change Pic.pull _ (Pic.pull _ (Pic.pull _ _)) ∈ U
      rw [← Pic.pull_comp, ← Pic.pull_comp]
      exact left hx
    · change Pic.pull _ (Pic.pull _ (Pic.pull _ _)) ∈ U
      rw [← Pic.pull_comp, ← Pic.pull_comp]
      exact (Pic.pull_comp prod.snd (Grass.π M 1) y).symm ▸ right hy
    · change Pic.pull _ _ ∈ U
      rw [map_add, ← Pic.pull_comp, ← Pic.pull_comp]
      have := right line
      rw [map_add, ← Pic.pull_comp] at this
      exact this

variable {ι : Type}

def piNone (F : ι → Space k) [IsEmpty ι] : Space.pi F ≅ pt k where
  hom := toPt _
  inv := Space.pi.lift (fun i => isEmptyElim i)
  hom_inv_id := by ext A x; exact funext (fun i => isEmptyElim i)
  inv_hom_id := rfl

def piSpot (F : ι → Space k) (i : ι) :
    Space.pi F ≅ F i ×ₛ Space.pi (fun j : {j // j ≠ i} => F j.val) := by
  classical
  let f := prod.lift (Space.pi.π F i)
    (Space.pi.lift fun j : {j // j ≠ i} => Space.pi.π F j.val)
  letI : IsIso f := (isIso_iff_bijective f).mpr fun A =>
    (Equiv.piSplitAt i (fun j => (F j) A)).bijective
  exact asIso f

lemma Palace.pi [Fintype ι] {F : ι → Space k} {d : ι → ℕ} {S}
    (h : ∀ i, Palace (F i) (d i) (Pic.pull (Space.pi.π F i) ⁻¹' S)) :
    Palace (Space.pi F) (∑ i, d i) S := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [Fintype.sum_empty]
      exact .iso (piNone F) (.start _)
    | inr hι =>
      obtain ⟨i⟩ := hι
      rw [Fintype.sum_eq_add_sum_subtype_ne d i]
      let J := {j // j ≠ i}
      let F' : J → Space k := fun j => F j.val
      let p := (piSpot F i).hom ≫ prod.snd
      have hh : Palace (Space.pi F') (∑ j : J, d j.val) (Pic.pull p ⁻¹' S) := by
        refine ih (Fintype.card J) ?_ (fun j => (h j.val).mono ?_) rfl
        · rw [← hn]
          exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
        · intro x hx
          change Pic.pull _ (Pic.pull _ _) ∈ S
          rw [← Pic.pull_comp]
          exact hx
      refine .iso (piSpot F i) (Palace.product (h i) hh ?_ ?_) <;> {
        intro x hx
        change Pic.pull _ (Pic.pull _ _) ∈ S
        rw [← Pic.pull_comp]
        exact hx }

variable {n : ℕ} {E : Type} (P : Profile n E) {w : List (Step n E)}

lemma Palace.congr_dim {S} (hd : e = d) (h : Palace X e S) : Palace X d S := by
  cases hd; exact h

lemma dress_palace :
    Palace (P.trimDress k) (∑ i, P.dim i) (picSpan (P.sashLine k)) := by
  refine Palace.pi fun i => .iso (P.sashIso k i) ?_
  refine .congr_dim (zero_add _) (.step _ (rank_warpBundle ..) (.start _) 0 ?_)
  rw [map_zero, add_zero]
  exact PicGenerated.line i

lemma cast_palace (a : Mosaic P.word)
    (h : Palace (a.velvet k) a.dim (picSpan (a.ruff k))) :
    Palace (P.castSpace a k) (P.castDim a) (picSpan (P.castLine a k)) := by
  refine Palace.product h (dress_palace _) (PicGenerated.maps _ (fun i => ?_))
    (PicGenerated.maps _ (fun i => PicGenerated.line (L := P.castLine a k) (.inr i)))
  have hh := PicGenerated.line (L := P.castLine a k) (.inl i)
  conv at hh => rhs; rw [Profile.castLine]
  cases he : (P.word.get i).down
  · rw [he, ite_eq_right (by decide)] at hh
    exact hh
  rw [ite_eq_left he, ← Pic.pull_cls, QC.Line.cls_dual, map_neg] at hh
  have h' := hh.neg
  rw [neg_neg] at h'
  exact h'

lemma velvet_palace_of_patches (a : Mosaic w)
    (h : ∀ b : a.Block, Palace (b.val.patch k) (FlagShape.dim b.val.wt)
      (picSpan fun i : {i // 0 < b.val.wt i} => b.val.patchDet k i.val)) :
    Palace (a.velvet k) a.dim (picSpan (a.ruff k)) := by
  refine Palace.pi (fun b => (h b).mono (PicGenerated.maps _ ?_))
  rintro ⟨i, hi⟩
  change PicGenerated _ (a.velvetDet k b i).cls
  have active : b.val.Active i := by
    by_contra hn
    exact hi.ne' (b.val.wt_other hn)
  have hh := PicGenerated.line (L := a.ruff k) (b.val.edge i)
  rw [a.ruff_edge _ b i active] at hh
  split at hh
  · exact hh
  · simpa using hh.neg

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
