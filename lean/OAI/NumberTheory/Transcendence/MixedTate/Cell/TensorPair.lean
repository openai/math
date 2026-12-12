module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Square
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-! # Tensoring pairs

For a candidate product boundary (`Cell.PairBoundary`), we give the comparison
map `tensorToPair` from the tensor pair to the product pair. We include the rows
of this map, compatibility with forgetting either boundary, and the theorem
that it induces a quasi-isomorphism on cochains if excision holds at the boundary.

For tensoring with a single object, see `tensorPairSingleIso` and
`tensorSinglePairIso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Prod
open Sum
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell

open ZArrow

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable (F : C × D ⥤ E) {X Y : C} {Z W : D} (f : Y ⟶ X) (g : W ⟶ Z)

def tensorPairSingleIso (Z : D) :
    tensor F (pair f) (single Z) ≅ pair (F.map (f ×ₘ 𝟙 Z)) :=
  tensorSingleRight F (pair f) Z ≪≫ mapPairIso _ f

def tensorSinglePairIso (X : C) (g : W ⟶ Z) :
    tensor F (single X) (pair g) ≅ pair (F.map (𝟙 X ×ₘ g)) :=
  tensorSingleLeft F X (pair g) ≪≫ mapPairIso _ g

lemma mapSingleIso_hom_spot (F : C ⥤ D) (X : C) :
    (mapSingleIso F X).hom.Spot () () (of (𝟙 (F.obj X))) :=
  ⟨⟨mapSingleIso_hom_f .., fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

lemma mapPairIso_hom_spot_inl (F : C ⥤ D) (f : Y ⟶ X) :
    (mapPairIso F f).hom.Spot (inl ()) (inl ()) (of (𝟙 (F.obj Y))) :=
  ((mapConeIso_hom_spot_inl ..).comp
    ((mapSingleIso_hom_spot ..).coneMap_inl _ _ _ (mapSingleIso_naturality F f).symm)).congr (by simp)

lemma mapPairIso_hom_spot_inr (F : C ⥤ D) (f : Y ⟶ X) :
    (mapPairIso F f).hom.Spot (inr ()) (inr ()) (of (𝟙 (F.obj X))) :=
  ((mapConeIso_hom_spot_inr ..).comp
    ((mapSingleIso_hom_spot ..).coneMap_inr _ _ _ (mapSingleIso_naturality F f).symm)).congr (by simp)

attribute [local implicit_reducible] sectL sectR

lemma tensorPairSingleIso_hom_spot_inl (Z : D) :
    (tensorPairSingleIso F f Z).hom.Spot (inl (), ()) (inl ()) (of (𝟙 (F.obj (Y,Z)))) :=
  ((tensorSingleRight_hom_spot ..).comp (mapPairIso_hom_spot_inl ..)).congr (by simp)

lemma tensorPairSingleIso_inv_spot_inl (Z : D) :
    (tensorPairSingleIso F f Z).inv.Spot (inl ()) (inl (), ()) (of (𝟙 (F.obj (Y,Z)))) :=
  Hom.Spot.inverse (tensorPairSingleIso_hom_spot_inl F f Z) _ (by simp) (by simp)

lemma tensorPairSingleIso_hom_spot_inr (Z : D) :
    (tensorPairSingleIso F f Z).hom.Spot (inr (), ()) (inr ()) (of (𝟙 (F.obj (X,Z)))) :=
  ((tensorSingleRight_hom_spot ..).comp (mapPairIso_hom_spot_inr ..)).congr (by simp)

lemma tensorPairSingleIso_inv_spot_inr (Z : D) :
    (tensorPairSingleIso F f Z).inv.Spot (inr ()) (inr (), ()) (of (𝟙 (F.obj (X,Z)))) :=
  Hom.Spot.inverse (tensorPairSingleIso_hom_spot_inr F f Z) _ (by simp) (by simp)

lemma tensorSinglePairIso_hom_spot_inl (X : C) (g : W ⟶ Z) :
    (tensorSinglePairIso F X g).hom.Spot ((), inl ()) (inl ()) (of (𝟙 (F.obj (X,W)))) :=
  ((tensorSingleLeft_hom_spot ..).comp (mapPairIso_hom_spot_inl ..)).congr (by simp)

lemma tensorSinglePairIso_inv_spot_inl (X : C) (g : W ⟶ Z) :
    (tensorSinglePairIso F X g).inv.Spot (inl ()) ((), inl ()) (of (𝟙 (F.obj (X,W)))) :=
  Hom.Spot.inverse (tensorSinglePairIso_hom_spot_inl F X g) _ (by simp) (by simp)

lemma tensorSinglePairIso_hom_spot_inr (X : C) (g : W ⟶ Z) :
    (tensorSinglePairIso F X g).hom.Spot ((), inr ()) (inr ()) (of (𝟙 (F.obj (X,Z)))) :=
  ((tensorSingleLeft_hom_spot ..).comp (mapPairIso_hom_spot_inr ..)).congr (by simp)

lemma tensorSinglePairIso_inv_spot_inr (X : C) (g : W ⟶ Z) :
    (tensorSinglePairIso F X g).inv.Spot (inr ()) ((), inr ()) (of (𝟙 (F.obj (X,Z)))) :=
  Hom.Spot.inverse (tensorSinglePairIso_hom_spot_inr F X g) _ (by simp) (by simp)

/-- Data of a product boundary with compatible maps. -/
structure PairBoundary where
  U : E
  toI : U ⟶ F.obj (X,Z)
  left : F.obj (Y,Z) ⟶ U
  right : F.obj (X,W) ⟶ U
  left_fac : left ≫ toI = F.map (f ×ₘ 𝟙 Z)
  right_fac : right ≫ toI = F.map (𝟙 X ×ₘ g)
  sq : F.map (f ×ₘ 𝟙 W) ≫ right = F.map (𝟙 Y ×ₘ g) ≫ left

namespace PairBoundary

lemma sq_comm :
    F.map (f ×ₘ 𝟙 W) ≫ F.map (𝟙 X ×ₘ g) =
      F.map (𝟙 Y ×ₘ g) ≫ F.map (f ×ₘ 𝟙 Z) := by
  rw [← F.map_comp, ← F.map_comp]; simp

/-- Horizontal map in the product square (from pair to pair). -/
abbrev rowMap :=
  pairMap _ _ _ _ (sq_comm F f g)

/-- Index change from product to cofiber square. -/
def idx : (Unit ⊕ Unit) × (Unit ⊕ Unit) ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) where
  toFun := fun (a,b) => Sum.elim (fun _ => inl b) (fun _ => inr b) a
  invFun := Sum.elim (fun b => (inl (),b)) (fun b => (inr (),b))
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

@[local simp] lemma idx_l (i j) : idx (inl i,j) = inl j := rfl
@[local simp] lemma idx_r (i j) : idx (inr i,j) = inr j := rfl

/-- Tensor two pairs by taking horizontal cones of vertical cones. -/
def tensorSquareIso :
    tensor F (pair f) (pair g) ≅ cone (rowMap F f g) :=
  diagIso idx
    (fun (i,j) => Sum.rec
      (fun _ => Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)) j)
      (fun _ => Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)) j) i)
    (fun (i,j) => Sum.rec
      (fun _ => Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)) j)
      (fun _ => Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)) j) i)
    (by rintro ⟨(_|_),(_|_)⟩ <;> rfl)
    (by
      rintro ⟨(⟨⟨⟩⟩|⟨⟨⟩⟩),(⟨⟨⟩⟩|⟨⟨⟩⟩)⟩ ⟨(⟨⟨⟩⟩|⟨⟨⟩⟩),(⟨⟨⟩⟩|⟨⟨⟩⟩)⟩ <;>
        simp [tensor_d, pair, rowMap, pairMap])
    (by rintro ⟨(_|_),(_|_)⟩ <;> exact comp_id _)
    (by rintro ⟨(_|_),(_|_)⟩ <;> exact comp_id _)

variable {F f g} (b : PairBoundary F f g)

/-- The total-cofiber product comparison map. -/
def tensorToPair : tensor F (pair f) (pair g) ⟶ pair b.toI :=
  (tensorSquareIso F f g).hom ≫
    squareToCone _ _ _ _
      (by rw [← singleMap_comp, ← singleMap_comp, sq_comm])
      _ (singleMap b.left) (singleMap b.right)
      (by rw [← singleMap_comp, ← singleMap_comp, b.sq])
      (by rw [← singleMap_comp, b.left_fac])
      (by rw [← singleMap_comp, b.right_fac])

lemma tensorToPair_f :
    b.tensorToPair.f = fun (i,j) => Sum.rec
      (fun _ => Sum.rec (fun _ _ => 0)
        (fun _ => Sum.rec (fun _ => of b.left) (fun _ => 0)) j)
      (fun _ => Sum.rec
        (fun _ => Sum.rec (fun _ => of b.right) (fun _ => 0))
        (fun _ => Sum.rec (fun _ => 0) (fun _ => of (𝟙 _))) j) i := by
  funext k z
  unfold tensorToPair tensorSquareIso
  rw [(diagIso_hom_row ..).comp_entry]
  rcases k with ⟨(_|_),(_|_)⟩
  · exact id_comp _
  · exact id_comp _
  · exact id_comp _
  · rcases z with _|_
    · exact id_comp _
    · exact (id_comp _).trans (delta_self ..)

lemma tensorToPair_ll (j) : b.tensorToPair.f (inl (), inl ()) j = 0 := by
  rw [tensorToPair_f]

lemma tensorToPair_row_lr :
    b.tensorToPair.Row (inl (), inr ()) (inl ()) (of b.left) :=
  ⟨by rw [tensorToPair_f], by rintro (_|_) h; exact (h rfl).elim; rw [tensorToPair_f]⟩

lemma tensorToPair_row_rl :
    b.tensorToPair.Row (inr (), inl ()) (inl ()) (of b.right) :=
  ⟨by rw [tensorToPair_f], by rintro (_|_) h; exact (h rfl).elim; rw [tensorToPair_f]⟩

lemma tensorToPair_row_rr :
    b.tensorToPair.Row (inr (), inr ()) (inr ()) (of (𝟙 (F.obj (X,Z)))) :=
  ⟨by rw [tensorToPair_f]; rfl, by rintro (_|_) h; rw [tensorToPair_f]; exact (h rfl).elim⟩

lemma pull_tensorToPair_qiso_of_pairMap (P : Eᵒᵖ ⥤ Cx)
    (h : (pull P (pairMap _ _ _ _ b.sq)).Qiso) :
    (pull P b.tensorToPair).Qiso := by
  rw [tensorToPair, pull_comp]
  exact (Cx.iso_qiso (pullIso P _)).comp
    (qiso_pull_squareToCone _ _ _ _ _ _ _ _ _ _ _ P h)

end PairBoundary

lemma coeffSquare (P : Cᵒᵖ ⥤ Cx) {X' Y' : C} {f : Y ⟶ X} {g : Y' ⟶ X'}
    {a : Y ⟶ Y'} {b : X ⟶ X'} (w : a ≫ g = f ≫ b) :
    (P.map f.op).comp (P.map b.op) = (P.map a.op).comp (P.map g.op) := by
  change P.map b.op ≫ P.map f.op = P.map g.op ≫ P.map a.op
  simpa using congrArg (fun z => P.map z.op) w.symm

lemma pull_pairMap_qiso_iff (P : Cᵒᵖ ⥤ Cx) {X' Y' : C} (f : Y ⟶ X) (g : Y' ⟶ X')
    (a : Y ⟶ Y') (b : X ⟶ X') (w : a ≫ g = f ≫ b) :
    (pull P (pairMap _ _ _ _ w)).Qiso ↔
      (Cx.fiber.map _ _ (coeffSquare P w)).Qiso := by
  constructor
  · intro h
    apply (Cx.iso_qiso (cohPairIso P g)).cancel_right
    rw [← cohPairIso_naturality P _ _ _ _ w]
    exact (Cx.iso_qiso _).comp h
  · intro h
    apply (Cx.iso_qiso (cohPairIso P f)).cancel_left
    rw [cohPairIso_naturality]
    exact h.comp (Cx.iso_qiso _)

namespace PairBoundary

variable {F f g} (b : PairBoundary F f g)

lemma pull_tensorToPair_qiso (P : Eᵒᵖ ⥤ Cx)
    (h : (Cx.fiber.map _ _ (coeffSquare P b.sq)).Qiso) :
    (pull P b.tensorToPair).Qiso :=
  b.pull_tensorToPair_qiso_of_pairMap P ((pull_pairMap_qiso_iff ..).mpr h)

private lemma inCone_row {A B : Cell C} (f : A ⟶ B) (i) :
    (inCone f).Row i (inr i) (of (𝟙 (B.X i))) :=
  ⟨delta_self .., by
    rintro (_|j) h
    · rfl
    · exact delta_of_ne _ (ne_of_apply_ne _ h.symm)⟩

/-- Forget right boundary. -/
@[reassoc] lemma tensorToPair_left :
    tensorMap F (𝟙 _) (inCone (singleMap g)) ≫ b.tensorToPair =
      (tensorPairSingleIso F f Z).hom ≫ pairMap _ _ b.left (𝟙 _)
        (by rw [b.left_fac, Category.comp_id]) := by
  ext ⟨i,j⟩ k
  rw [((Hom.Row.id i).tensorMap F (inCone_row (singleMap g) j)).comp_entry]
  rw [tensorZ_id, tensorToPair_f]
  cases j
  rcases i with ⟨⟨⟩⟩|⟨⟨⟩⟩
  · rw [(tensorPairSingleIso_hom_spot_inl F f Z).post]
    rcases k with _|_ <;> rfl
  · rw [(tensorPairSingleIso_hom_spot_inr F f Z).post]
    rcases k with _|_ <;> rfl

/-- Forget left boundary. -/
@[reassoc] lemma tensorToPair_right :
    tensorMap F (inCone (singleMap f)) (𝟙 _) ≫ b.tensorToPair =
      (tensorSinglePairIso F X g).hom ≫ pairMap _ _ b.right (𝟙 _)
        (by rw [b.right_fac, Category.comp_id]) := by
  ext ⟨i,j⟩ k
  rw [((inCone_row (singleMap f) i).tensorMap F (Hom.Row.id j)).comp_entry]
  rw [tensorZ_id, tensorToPair_f]
  cases i
  rcases j with ⟨⟨⟩⟩|⟨⟨⟩⟩
  · rw [(tensorSinglePairIso_hom_spot_inl F X g).post]
    rcases k with _|_ <;> rfl
  · rw [(tensorSinglePairIso_hom_spot_inr F X g).post]
    rcases k with _|_ <;> rfl

end PairBoundary

private lemma rows {A B : Cell C} {f g : A ⟶ B} {i j a b}
    (hf : f.Row i j a) (hg : g.Row i j b) (h : a = b) (k) :
    f.f i k = g.f i k :=
  hf.unique (h ▸ hg) _

open PairBoundary in
@[reassoc] lemma tensorPairSingleIso_inCone (Z : D) :
    tensorMap F (inCone (singleMap f)) (𝟙 _) ≫ (tensorPairSingleIso F f Z).hom =
      (tensorSingleIso F X Z).hom ≫ inCone _ := by
  ext ⟨⟨⟩,⟨⟩⟩ k
  exact rows
    (((inCone_row ..).tensorMap F (Hom.Row.id _)).comp
      (tensorPairSingleIso_hom_spot_inr ..).toRow)
    ((tensorSingleIso_hom_spot ..).toRow.comp (inCone_row ..))
    (by rw [tensorZ_id]; rfl) k

open PairBoundary in
@[reassoc] lemma tensorSinglePairIso_inCone (X : C) (g : W ⟶ Z) :
    tensorMap F (𝟙 _) (inCone (singleMap g)) ≫ (tensorSinglePairIso F X g).hom =
      (tensorSingleIso F X Z).hom ≫ inCone _ := by
  ext ⟨⟨⟩,⟨⟩⟩ k
  exact rows
    (((Hom.Row.id _).tensorMap F (inCone_row ..)).comp
      (tensorSinglePairIso_hom_spot_inr ..).toRow)
    ((tensorSingleIso_hom_spot ..).toRow.comp (inCone_row ..))
    (by rw [tensorZ_id]; rfl) k

end OAI.NumberTheory.Transcendence.Cell
