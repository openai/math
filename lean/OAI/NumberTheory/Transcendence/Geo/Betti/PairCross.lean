module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorPair

/-! # Compatibility of Künneth and relative cup product

* `Cell.extCupBLeft`, `extCupBRight`: external cup product of relative and
  absolute cohomology. Definition: pull both back then relative cup product.
  `Cell.pairLeftB_crossB`, etc. identify these with the Cell cross product
  via `tensorPairSingleIso` etc.
* `Cell.PairBoundary.Admits.extCupB`: external product of two relative classes.
  Definition: external product of relative cocycles as a cocycle on the
  product square, modulo coboundaries, transporting to the pair via excision.
  This standard definition matches our model by cells:
  - The cells `pair f`, `pair g` comprise two schemes each, the tensor cell
    comprises the four schemes in the product square.
  - Cell cochains are the total complex. `tensorToPair` induces the map
    from relative cochains of the product pair to square cochains
    (pull back boundary cochain to both sides).
  - The cell external product on cochains is levelwise ordinary
    Alexander–Whitney external product with Koszul signs
    (internal degree of left cochain crossing cell degree on the right);
    see `Cx.Cross.val_cell'`.
  - `Admits` is the quasi-iso hypothesis. Supplied separately when both pairs are
    closed and boundary taken to be the union.
  Restriction of this product to either boundary on its own is the product
  with one absolute input as above.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open CartesianMonoidalCategory

namespace OAI.NumberTheory.Transcendence

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

namespace Cx.PairingF
open Cell

variable {P Q S : Cᵒᵖ ⥤ Cx} (p : PairingF P Q S) {B A : C} (f : B ⟶ A) (Z : C)


lemma cross_cell_relLeft :
    (p.cross.cell (pair f) (Cell.single Z)).Maps
      (p.naturality (f ⊗ₘ 𝟙 Z).op).relLeft
      ((fiber.map (P.map (fst A Z).op) (P.map (fst B Z).op)
          (by ext; rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
            map_op_f_twice, map_op_f_twice, tensorHom_fst])).comp
        (cohPairIso P f).hom)
      ((Q.map (snd A Z).op).comp (cohSingleIso Q Z).hom)
      ((cohPairIso S _).hom.comp
        (pull S (tensorPairSingleIso (MonoidalCategory.tensor C) f Z).inv)) := by
  intro i j k h x y
  simp only [Hom.comp_f, AddMonoidHom.comp_apply]
  ext
  · rw [fst_cohPairIso,
      (tensorPairSingleIso_inv_spot_inr ..).toRow.val_pull]
    simp [p.cross.val_cell_right h x y _ () (zero_add j) h, cross_app]
  · rw [snd_cohPairIso,
      (tensorPairSingleIso_inv_spot_inl ..).toRow.val_pull, Pairing.Maps.snd_relLeft,
      map_op_f_twice]
    simp [p.cross.val_cell_right h x y _ () (zero_add j) (show i-1+j=k-1 by omega), cross_app]

lemma cross_cell_relRight :
    (p.cross.cell (Cell.single Z) (pair f)).Maps
      (p.naturality (𝟙 Z ⊗ₘ f).op).relRight
      ((P.map (fst Z A).op).comp (cohSingleIso P Z).hom)
      ((fiber.map (Q.map (snd Z A).op) (Q.map (snd Z B).op)
          (by ext; rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
            map_op_f_twice, map_op_f_twice, tensorHom_snd])).comp
        (cohPairIso Q f).hom)
      ((cohPairIso S _).hom.comp
        (pull S (tensorSinglePairIso (MonoidalCategory.tensor C) Z f).inv)) := by
  intro i j k h x y
  simp only [Hom.comp_f, AddMonoidHom.comp_apply]
  ext
  · rw [fst_cohPairIso,
      (tensorSinglePairIso_inv_spot_inr ..).toRow.val_pull]
    simp [p.cross.val_cell' h x y () _ (zero_add i) h, cross_app]
  · rw [snd_cohPairIso,
      (tensorSinglePairIso_inv_spot_inl ..).toRow.val_pull, Pairing.Maps.snd_relRight,
      map_op_f_twice]
    simp [p.cross.val_cell' h x y () _ (zero_add i) (show i+(j-1)=k-1 by omega), cross_app]

end Cx.PairingF

namespace Cell
open Betti
variable (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R]
  {i j k : ℤ} {B A : C} (f : B ⟶ A) (Z : C)

lemma left_cross_sq :
    (F.map (fst A Z)).hom.comp (F.map (f ⊗ₘ 𝟙 Z)).hom =
      (F.map f).hom.comp (F.map (fst B Z)).hom := by
  exact congrArg (·.hom) (show F.map (f ⊗ₘ 𝟙 Z) ≫ F.map (fst A Z) = F.map (fst B Z) ≫ F.map f by
    rw [← F.map_comp, ← F.map_comp, tensorHom_fst])

lemma pairS_crossS_left (h : i+j=k) (x : (pair f).HS F R i) (y : (single Z).HS F R j) :
    pairS F R k (f ⊗ₘ 𝟙 Z)
      (pullS F R k (tensorPairSingleIso (MonoidalCategory.tensor C) f Z).inv
        (crossS F R h x y)) =
      relCupLeftH h
        (relPullH R _ _ _ _ (left_cross_sq F f Z) i (pairS F R i f x))
        (pullH R (F.map (snd A Z)).hom j (singleS F R j Z y)) := by
  have e := ((viaCup F (AddMonoidHom.mul : R →+ R →+ R)).cross_cell_relLeft f Z).H h x y
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H, Cx.Hom.comp_H] at e
  exact e

lemma right_cross_sq :
    (F.map (snd Z A)).hom.comp (F.map (𝟙 Z ⊗ₘ f)).hom =
      (F.map f).hom.comp (F.map (snd Z B)).hom := by
  exact congrArg (·.hom) (show F.map (𝟙 Z ⊗ₘ f) ≫ F.map (snd Z A) = F.map (snd Z B) ≫ F.map f by
    rw [← F.map_comp, ← F.map_comp, tensorHom_snd])

lemma pairS_crossS_right (h : i+j=k) (x : (single Z).HS F R i) (y : (pair f).HS F R j) :
    pairS F R k (𝟙 Z ⊗ₘ f)
      (pullS F R k (tensorSinglePairIso (MonoidalCategory.tensor C) Z f).inv
        (crossS F R h x y)) =
      relCupRightH h
        (pullH R (F.map (fst Z A)).hom i (singleS F R i Z x))
        (relPullH R _ _ _ _ (right_cross_sq F f Z) j (pairS F R j f y)) := by
  have e := ((viaCup F (AddMonoidHom.mul : R →+ R →+ R)).cross_cell_relRight f Z).H h x y
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H, Cx.Hom.comp_H] at e
  exact e

end Cell

namespace Cell
open Betti

variable {S : Scheme.{0}} (s : S.pt ℂ) {X Y Z W : SFT S}
  {R : Type} [CommRing R] {i j k : ℤ} (h : i+j=k)

def extCupBLeft (f : Y ⟶ X) (Z : SFT S) (h : i+j=k) :
    relCohom R (f.an s) i →ₗ[R] cohom R (Z.pt s) j →ₗ[R]
      relCohom R ((SFT.prodMap f (𝟙 Z)).an s) k :=
  (relCupLeftH h).compl₁₂
    (relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_fst f (𝟙 Z))) i)
    (pullH R ((X.snd Z).an s) j)

def extCupBRight (X : SFT S) (g : W ⟶ Z) (h : i+j=k) :
    cohom R (X.pt s) i →ₗ[R] relCohom R (g.an s) j →ₗ[R]
      relCohom R ((SFT.prodMap (𝟙 X) g).an s) k :=
  (relCupRightH h).compl₁₂
    (pullH R ((X.fst Z).an s) i)
    (relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_snd (𝟙 X) g)) j)

variable {f : Y ⟶ X} {g : W ⟶ Z}

lemma extCupBLeft_apply (x : relCohom R (f.an s) i) (y) :
    extCupBLeft s f Z h x y =
      relCupLeftH h
        (relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_fst f (𝟙 Z))) i x)
        (pullH R ((X.snd Z).an s) j y) := rfl

lemma extCupBRight_apply (x) (y : relCohom R (g.an s) j) :
    extCupBRight s X g h x y =
      relCupRightH h
        (pullH R ((X.fst Z).an s) i x)
        (relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_snd (𝟙 X) g)) j y) := rfl

abbrev pairLeftB (s : S.pt ℂ) (R : Type) [CommRing R] (k : ℤ) (f : Y ⟶ X) (Z : SFT S) :
    (pair f ⊗ single Z).HB s R k ≃ₗ[R] relCohom R ((SFT.prodMap f (𝟙 Z)).an s) k :=
  pullBIso s R k (tensorPairSingleIso (SFT.prodFunctor S) f Z).symm ≪≫ₗ
    pairB s R k (SFT.prodMap f (𝟙 Z))

lemma pairLeftB_crossB (x : (pair f).HB s R i) (y : (single Z).HB s R j) :
    pairLeftB s R k f Z (crossB s R h x y) =
      extCupBLeft s f Z h (pairB s R i f x) (singleB s R j Z y) :=
  pairS_crossS_left (SFT.anFunctor s) R f Z h x y

abbrev pairRightB (s : S.pt ℂ) (R : Type) [CommRing R] (k : ℤ) (X : SFT S) (g : W ⟶ Z) :
    (single X ⊗ pair g).HB s R k ≃ₗ[R] relCohom R ((SFT.prodMap (𝟙 X) g).an s) k :=
  pullBIso s R k (tensorSinglePairIso (SFT.prodFunctor S) X g).symm ≪≫ₗ
    pairB s R k (SFT.prodMap (𝟙 X) g)

lemma pairRightB_crossB (x : (single X).HB s R i) (y : (pair g).HB s R j) :
    pairRightB s R k X g (crossB s R h x y) =
      extCupBRight s X g h (singleB s R i X x) (pairB s R j g y) :=
  pairS_crossS_right (SFT.anFunctor s) R g X h x y

lemma extCupBLeft_const_one (x : relCohom R (f.an s) i) :
    extCupBLeft s f Z (add_zero i) x (constClass _ 1) =
      relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_fst f (𝟙 Z))) i x := by
  rw [extCupBLeft_apply, pullH_constClass, relCupLeftH_one]

lemma extCupBRight_const_one (y : relCohom R (g.an s) j) :
    extCupBRight s X g (zero_add j) (constClass _ 1) y =
      relPullH R _ _ _ _ (SFT.an_comm s (SFT.prodMap_snd (𝟙 X) g)) j y := by
  rw [extCupBRight_apply, pullH_constClass, relCupRightH_one]

namespace PairBoundary

attribute [local implicit_reducible] SFT.prodFunctor

variable (b : PairBoundary (SFT.prodFunctor S) f g)

/-- The hypothesis for the relative cross product. -/
def Admits (b : PairBoundary (SFT.prodFunctor S) f g) (s : S.pt ℂ)
    (R : Type) [CommRing R] : Prop :=
  (pull (via (SFT.anFunctor s) R) b.tensorToPair).Qiso

variable {b s} (hb : b.Admits s R)

def Admits.pairPairB (hb : b.Admits s R) (k : ℤ) :
    (pair f ⊗ pair g).HB s R k ≃ₗ[R] relCohom R (b.toI.an s) k :=
  (LinearEquiv.ofBijective (pullB s R k b.tensorToPair) (hb k)).symm ≪≫ₗ pairB s R k b.toI

lemma Admits.pairPairB_pull (x : (pair b.toI).HB s R k) :
    hb.pairPairB k (pullB s R k b.tensorToPair x) = pairB s R k b.toI x :=
  congrArg (pairB s R k b.toI)
    ((LinearEquiv.ofBijective (pullB s R k b.tensorToPair) (hb k)).symm_apply_apply x)

def Admits.extCupB (hb : b.Admits s R) (h : i+j=k) :
    relCohom R (f.an s) i →ₗ[R] relCohom R (g.an s) j →ₗ[R]
      relCohom R (b.toI.an s) k :=
  ((crossB s R h).compl₁₂
      (pairB s R i f).symm.toLinearMap (pairB s R j g).symm.toLinearMap).compr₂
    (hb.pairPairB k).toLinearMap

lemma Admits.pairPairB_crossB (x : (pair f).HB s R i) (y : (pair g).HB s R j) :
    hb.pairPairB k (crossB s R h x y) =
      hb.extCupB h (pairB s R i f x) (pairB s R j g y) := by
  simp [extCupB]

lemma left_with_id (b : PairBoundary (SFT.prodFunctor S) f g) :
    SFT.prodMap f (𝟙 Z) ≫ 𝟙 (X.prod Z) = b.left ≫ b.toI := by
  rw [Category.comp_id, b.left_fac]; rfl

lemma Admits.pairPairB_left (z : (pair f ⊗ pair g).HB s R k) :
    relPullH R _ _ _ _ (SFT.an_comm s b.left_with_id) k (hb.pairPairB k z) =
      pairLeftB s R k f Z
        (pullB s R k (𝟙 _ ⊗ₘ inCone (singleMap g)) z) := by
  obtain ⟨z,rfl⟩ := (show Function.Surjective (pullB s R k b.tensorToPair) from (hb k).2) z
  rw [hb.pairPairB_pull]
  have e := b.tensorToPair_left
  erw [← pairB_pullB s R k _ _ _ _ b.left_with_id.symm]
  have e' := congrArg (fun t => pullB s R k t z) e
  unfold pullB at e'
  simp only [pullS_comp,LinearMap.comp_apply] at e'
  erw [e']
  exact congrArg (pairB s R k (SFT.prodMap f (𝟙 Z))) ((pullBIso s R k
    (tensorPairSingleIso (SFT.prodFunctor S) f Z)).symm_apply_apply _).symm

lemma Admits.left_extCupB (x : relCohom R (f.an s) i) (y : relCohom R (g.an s) j) :
    relPullH R _ _ _ _ (SFT.an_comm s b.left_with_id) k (hb.extCupB h x y) =
      extCupBLeft s f Z h x (πH R (g.an s) j y) := by
  obtain ⟨x,rfl⟩ := (pairB s R i f).surjective x
  obtain ⟨y,rfl⟩ := (pairB s R j g).surjective y
  rw [← hb.pairPairB_crossB, hb.pairPairB_left, πH_pairB]
  erw [pullS_crossS, pullS_id]
  exact pairLeftB_crossB ..

lemma right_with_id (b : PairBoundary (SFT.prodFunctor S) f g) :
    SFT.prodMap (𝟙 X) g ≫ 𝟙 (X.prod Z) = b.right ≫ b.toI := by
  rw [Category.comp_id, b.right_fac]; rfl

lemma Admits.pairPairB_right (z : (pair f ⊗ pair g).HB s R k) :
    relPullH R _ _ _ _ (SFT.an_comm s b.right_with_id) k (hb.pairPairB k z) =
      pairRightB s R k X g
        (pullB s R k (inCone (singleMap f) ⊗ₘ 𝟙 _) z) := by
  obtain ⟨z,rfl⟩ := (show Function.Surjective (pullB s R k b.tensorToPair) from (hb k).2) z
  rw [hb.pairPairB_pull]
  have e := b.tensorToPair_right
  erw [← pairB_pullB s R k _ _ _ _ b.right_with_id.symm]
  have e' := congrArg (fun t => pullB s R k t z) e
  unfold pullB at e'
  simp only [pullS_comp,LinearMap.comp_apply] at e'
  erw [e']
  exact congrArg (pairB s R k (SFT.prodMap (𝟙 X) g)) ((pullBIso s R k
    (tensorSinglePairIso (SFT.prodFunctor S) X g)).symm_apply_apply _).symm

lemma Admits.right_extCupB (x : relCohom R (f.an s) i) (y : relCohom R (g.an s) j) :
    relPullH R _ _ _ _ (SFT.an_comm s b.right_with_id) k (hb.extCupB h x y) =
      extCupBRight s X g h (πH R (f.an s) i x) y := by
  obtain ⟨x,rfl⟩ := (pairB s R i f).surjective x
  obtain ⟨y,rfl⟩ := (pairB s R j g).surjective y
  rw [← hb.pairPairB_crossB, hb.pairPairB_right, πH_pairB]
  erw [pullS_crossS, pullS_id]
  exact pairRightB_crossB ..

end PairBoundary
end Cell
end OAI.NumberTheory.Transcendence
