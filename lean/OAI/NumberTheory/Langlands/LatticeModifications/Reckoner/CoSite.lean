module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.LatticeModifications.Spark
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Lyre
import OAI.CategoryTheory.Langlands.ReductionTensor

/-! Co-site multiplication of physical recession offers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac

set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} (o : Outpost B)
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (t : Terrain l y)

omit [VelocityKit] in
private theorem times_eq {a b c} (e : CatWords a b c) :
    ((B.lib S).map o.cast).mul a b c = (merge o.cast e).hom := by
  let i := B.rep.tensIso (B.Addr S a) (B.Addr S b)
  let j := B.rep.gate (_root_.OAI.NumberTheory.Langlands.LatticeModifications.stack.merge (tagset B S) e)
  change (o.cast.mul _ _).hom ≫ₐ o.cast.map ((B.lib S).mul ..) =
    ((o.cast.mul _ _).hom ≫ₐ o.cast.map i.hom) ≫ₐ o.cast.map j.hom
  rw [show (B.lib S).mul a b c = i.hom ≫ₐ j.hom from B.rep.lib_mul (tagset B S) e]
  erw [AF.map_seq, Mor.seq_assoc]
  rfl

variable (z : Badge → ℕ) {A D J : Badges}

abbrev down (a : A ⊆ J) (P : t.poses J) : t.poses A :=
  P.restrict (Finset.image_subset_image a)

private lemma narrower (a : A ⊆ J) {n} (P : t.poses J) (h : t.Allows (J.withZoom z) n P) :
    t.Allows (A.withZoom z) n (down o t a P) ∧
      o.vox.rect t (A.withZoom z) (down o t a P) = o.vox.rect t (A.withZoom z) P :=
  ⟨⟨h.1.restrict _, (h.mono (Badges.withZoom_mono a) le_rfl).2⟩,
    t.rect_restrict _ _ _ _ fun _ hi =>
      Finset.mem_image_of_mem _ (Badges.mem_withZoom.mp hi).1⟩

theorem cosite (e : CatWords A D J) {n} (P : t.poses J) (h : t.Allows (J.withZoom z) n P) :
    let offer w (X : Badges) (Q : t.poses X) := genRed w (o.vox.rect t (X.withZoom z) Q)
    let stack := ((B.lib S).map o.cast).mul (A.withZoom z) (D.withZoom z) (J.withZoom z)
    t.Allows (A.withZoom z) n (down o t e.left P) ∧
    t.Allows (D.withZoom z) n (down o t e.right P) ∧
    ∀ w : ℝ, offer w J P = ((win w).map stack).push
      ((offer w A (down o t e.left P)).tensor (offer w D (down o t e.right P))) := by
  have ha := narrower o t z e.left P h
  have hd := narrower o t z e.right P h
  refine ⟨ha.1, hd.1, fun w => ?_⟩
  let i := merge (S := S) o.cast (e.zoom_in z)
  have jp : ((gen o.C).map i.inv).push (o.vox.rect t (J.withZoom z) P) =
      (o.vox.rect t (A.withZoom z) P).tensor (o.vox.rect t (D.withZoom z) P) := by
    unfold Vox.rect
    rw [← o.vox.panelCut_merge _ _ _ _ _ (e.zoom_in z)]
    exact push_merge_inv (F := o.cast) (e.zoom_in z) _ _
  dsimp only
  rw [ha.2, hd.2, times_eq o (e.zoom_in z)]
  erw [← genRed_tensor, ← genRed_push i.hom_isIso.strictMono, ← jp, ← Mor.seq_push,
    ← AF.map_seq, IsoA.inv_hom, AF.map_aid, Mor.aid_push]

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
