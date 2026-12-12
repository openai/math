module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.API

/-!
# Tensor compatibility of relative cobar

* `actIso` moves an external tensor past cobar. Naturality, compatibility
  with truncation and basepoint.
* As a consequence, cobar on a constant family at y is that family tensored
  with the normalized path cell (`constantIso`).
* `act` and `actMap` are abbreviations for tensor and tensorMap along
  `relProd`, the bifunctor for external product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Cell
open FreeAbelianGroup (of)

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C} (x : 𝟙_ C ⟶ U) (n : ℕ)
variable (A : Cell C) (X : Cell (Over U))

@[implicit_reducible] def relProd (U : C) : C × Over U ⥤ Over U where
  obj p := Over.mk (snd p.1 p.2.left ≫ p.2.hom)
  map f := Over.homMk (f.1 ⊗ₘ f.2.left) (by
    change _ ≫ snd _ _ ≫ _ = _
    erw [tensorHom_snd_assoc, Over.w]; rfl)
  map_id _ := by ext; exact id_tensorHom_id _ _
  map_comp _ _ := by ext; exact (tensorHom_comp_tensorHom ..).symm

abbrev act := Cell.tensor (relProd U) A X

abbrev actMap {A B : Cell C} {X Y : Cell (Over U)} (f : A ⟶ B) (g : X ⟶ Y) :
    act A X ⟶ act B Y := tensorMap (relProd U) f g

local notation "T" => MonoidalCategory.tensor C

def taut (U : C) : (𝟭 C).prod (Over.forget U) ⋙ T ≅ relProd U ⋙ Over.forget U :=
  Iso.refl _

def forgetAct : forget (act A X) ≅ A ⊗ forget X :=
  (tensorComparisonIso A X (taut U)).symm ≪≫ whiskerRightIso A.mapIdIso _

lemma forgetAct_mark (i : A.ι) (j : X.ι) :
    (forgetAct A X).hom.Mark (i,j) (i,j) (𝟙 _) := by
  have g : (tensorComparisonIso A X (taut U)).inv.Mark (i,j) (i,j) (𝟙 _) :=
    tensorComparisonIso_inv_spot A X (taut U) (i,j)
  have h : A.mapIdIso.hom.Mark i i (𝟙 _) := A.mapIdIso_hom_spot _
  exact (g.comp (h.right (forget X) j)).cong
    (by erw [Category.id_comp, id_whiskerRight]; rfl)

@[reassoc] lemma forgetAct_naturality {A B : Cell C} {X Y : Cell (Over U)}
    (f : A ⟶ B) (g : X ⟶ Y) :
    forgetMap (actMap f g) ≫ (forgetAct B Y).hom =
      (forgetAct A X).hom ≫ (f ⊗ₘ forgetMap g) := by
  simp only [forgetAct, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [Iso.eq_inv_comp, tensorComparisonIso_hom]
  unfold forgetMap actMap
  rw [← tensorComparison_naturality_assoc, ← tensorComparisonIso_hom,
      Iso.hom_inv_id_assoc]
  rw [tensorHom_eq, whiskerRight_eq, whiskerRight_eq, tensorMap_comp_tensorMap,
      tensorMap_comp_tensorMap, Category.id_comp, Category.comp_id, mapIdIso_naturality]

namespace Action

def letter (L : Cell C) :
    forget (act A X) ⊗ L ≅ A ⊗ forget X ⊗ L :=
  whiskerRightIso (forgetAct A X) _ ≪≫ α_ _ _ _

lemma letter_mark (L : Cell C) (i : A.ι) (j : X.ι) (k : L.ι) :
    (letter A X L).hom.Mark ((i,j),k) (i,j,k)
      (α_ (A.X i) (X.X j).left (L.X k)).hom := by
  have h : (α_ A (forget X) L).hom.Mark ((i,j),k) (i,j,k)
      (α_ (A.X i) (X.X j).left (L.X k)).hom := associator_hom_spot ..
  exact (((forgetAct_mark A X i j).right L k).comp h).cong
    (by erw [id_whiskerRight, Category.id_comp])

@[reassoc] lemma letter_change {L M : Cell C} (f : L ⟶ M) :
    forget (act A X) ◁ f ≫ (letter A X M).hom =
      (letter A X L).hom ≫ A ◁ (forget X ◁ f) := by
  simp [letter, whisker_exchange_assoc]

@[reassoc] lemma letter_natural {A B : Cell C} {X Y : Cell (Over U)}
    (L : Cell C) (f : A ⟶ B) (g : X ⟶ Y) :
    forgetMap (actMap f g) ▷ L ≫ (letter B Y L).hom =
    (letter A X L).hom ≫ (f ⊗ₘ (forgetMap g ▷ L)) := by
  simp only [letter, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, forgetAct_naturality, comp_whiskerRight_assoc]
  rw [← tensorHom_id (f ⊗ₘ forgetMap g), associator_naturality, tensorHom_id]

lemma letter_δ {k : ℕ} (a : Fin (k+2)) :
    Rel.δ x (act A X) a ≫ (letter A X _).hom =
    (letter A X _).hom ≫ A ◁ Rel.δ x X a := by
  ext ⟨⟨i,j⟩, _⟩ l
  exact ((Rel.δ_mark x (act A X) a (i,j)).comp
    (letter_mark A X (single (pw U (k+1))) i j ())).cmp
    ((letter_mark A X (single (pw U k)) i j ()).comp
      ((Rel.δ_mark x X a j).left A i))
    (rface_assoc x (X.X j).hom (A.X i) a) l

@[reassoc] lemma letter_rel (k : ℕ) :
    Rel.d x (act A X) k ≫ (letter A X _).hom =
    (letter A X _).hom ≫ A ◁ Rel.d x X k := by
  simp only [Rel.d, alt_comp, whisker_alt, comp_alt, letter_δ]

abbrev F (A : Cell C) := tensorLeftDG T A

lemma whisker_m (A : Cell C) {P Q : Cell C} (f : P ⟶ Q) :
    (A ◁ f).mat = (F A).map f.mat := (wkL_mat T f).symm

lemma letter_d (k : ℕ) :
    (letter A X _).hom ≫ (F A).mapHom (d x X k) =
      d x (act A X) k ≫ (letter A X _).hom := by
  unfold F
  rw [tensorLeftDG_mapHom, ← whiskerLeft_eq]
  simp only [d, inBlock, outBlock, whiskerLeft_comp, Category.assoc]
  rw [letter_change, letter_rel_assoc, letter_change_assoc]

end Action

open Action

/-- External products commute with relative cobar. -/
def actIso : obj x n (act A X) ≅ A ⊗ obj x n X :=
  (frame x n (act A X)).mapIso ((frame x n X).map (F A))
    (fun k => letter A X (block x k)) (letter_d x A X)

lemma o_actIso (k : ℕ) :
    (frame x n (act A X)).o k ≫ₘ (actIso x n A X).hom.mat =
    (letter A X (block x k)).hom.mat ≫ₘ (F A).map ((frame x n X).o k) :=
  (frame x n (act A X)).o_mapIso ((frame x n X).map (F A))
    (fun k => letter A X (block x k)) (letter_d x A X) k

/-- Passing a product morphism through a square whiskered on the left. -/
lemma tensor_move {A B P Q R S : Cell C}
    {s : Mat P Q} {t : Mat R S} {g : P ⟶ R} {h : Q ⟶ S}
    (e : s ≫ₘ h.mat = g.mat ≫ₘ t) (f : A ⟶ B) :
    (F A).map s ≫ₘ (f ⊗ₘ h).mat = (f ⊗ₘ g).mat ≫ₘ (F B).map t := by
  have nat : DGF.Natural (F A) (F B) (fun P => f ▷ P) := natural_tensorLeft T f
  rw [tensorHom_def, tensorHom_def, Hom.comp_mat, Hom.comp_mat,
    Mat.assoc_of (nat s), Mat.assoc, Mat.assoc, whisker_m, whisker_m,
    ← DGF.map_comp, e, DGF.map_comp]

@[reassoc] lemma actIso_naturality {A B : Cell C} {X Y : Cell (Over U)}
    (f : A ⟶ B) (g : X ⟶ Y) :
    map x n (actMap f g) ≫ (actIso x n B Y).hom =
    (actIso x n A X).hom ≫ (f ⊗ₘ map x n g) := by
  apply Hom.mat_injective
  apply (frame x n (act A X)).preExt
  intro k
  rw [Hom.comp_mat, Hom.comp_mat, Mat.assoc_of (o_map ..), Mat.assoc, o_actIso,
    Mat.assoc_of (o_actIso ..), Mat.assoc, tensor_move (o_map x n g k) f,
    ← Mat.assoc, ← Hom.comp_mat, letter_natural, Hom.comp_mat, Mat.assoc]

@[reassoc] lemma actIso_project {m} (h : m ≤ n) :
    project x h (act A X) ≫ (actIso x m A X).hom =
      (actIso x n A X).hom ≫ A ◁ project x h X := by
  apply Hom.mat_injective
  apply (frame x n (act A X)).preExt
  intro k
  rw [Hom.comp_mat, Hom.comp_mat, Mat.assoc_of (o_project ..), o_actIso,
    Mat.assoc_of (o_actIso ..), Mat.assoc, whisker_m, ← DGF.map_comp, o_project]

lemma letter_unit :
    (letter A X (𝟙_ (Cell C))).hom ≫ A ◁ (ρ_ _).hom =
    (ρ_ _).hom ≫ (forgetAct A X).hom := by
  simp [letter]

@[reassoc] lemma actIso_head :
    (actIso x n A X).hom ≫ A ◁ head x n X =
    head x n (act A X) ≫ (forgetAct A X).hom := by
  apply Hom.mat_injective
  apply (frame x n (act A X)).preExt
  intro k
  rw [Hom.comp_mat, Hom.comp_mat, Mat.assoc_of (o_actIso ..), Mat.assoc,
    whisker_m, ← DGF.map_comp, ← Mat.assoc ((frame ..).o k)]
  cases k with
  | zero =>
    rw [o_head, o_head, ← whisker_m, ← Hom.comp_mat, ← Hom.comp_mat]
    exact congrArg Hom.mat (letter_unit ..)
  | succ => rw [o_head_succ, o_head_succ]; simp

/-- Compatibility with the basepoint construction. Given
g : D(at x) → A × X and f : B(at x) → X that form a commutative
square after forgetting, the same holds for the maps into the cobar. -/
lemma via_act {B D : Cell C} (g : D.map (atPt x) ⟶ act A X) (f : B.map (atPt x) ⟶ X)
    (e : D ⟶ A ⊗ B)
    (h : (atPtIso x _).inv ≫ forgetMap g ≫ (forgetAct A X).hom =
         e ≫ A ◁ ((atPtIso x _).inv ≫ forgetMap f)) :
    via x n g ≫ (actIso x n A X).hom = e ≫ A ◁ via x n f := by
  apply Hom.mat_injective
  rw [Hom.comp_mat, via_mat, Mat.assoc, o_actIso, ← Mat.assoc, ← Hom.comp_mat,
    Hom.comp_mat e _, whisker_m, via_mat, DGF.map_comp, ← whisker_m,
    ← Mat.assoc e.mat, ← Hom.comp_mat]
  apply congrArg (fun (p : D ⟶ A ⊗ forget X ⊗ block x 0) =>
    p.mat ≫ₘ (F A).map ((frame x n X).o 0))
  have un : (ρ_ _).inv ≫ (letter A X (block x 0)).hom =
      (forgetAct A X).hom ≫ A ◁ (ρ_ _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← letter_unit,
      Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
    rfl
  simp only [Category.assoc, un]
  rw [← Category.assoc (forgetMap g), ← Category.assoc, h,
    Category.assoc, ← whiskerLeft_comp, Category.assoc]

/-! ## Constant family -/

variable (y : 𝟙_ C ⟶ U)

def atRight (y : 𝟙_ C ⟶ U) :
    Prod.sectL C (Over.mk y) ⋙ relProd U ≅ atPt y :=
  NatIso.ofComponents
    (fun A => Over.isoMk (ρ_ A) (by
      change (ρ_ A).hom ≫ toUnit A ≫ y = snd A (𝟙_ C) ≫ y
      rw [comp_toUnit_assoc, toUnit_unique (toUnit _) (snd A (𝟙_ C))]))
    (fun f => by
      ext
      change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f
      simp)

def actPoint (y : 𝟙_ C ⟶ U) (A : Cell C) : act A (point y) ≅ A.map (atPt y) :=
  tensorSingleRight (relProd U) A (Over.mk y) ≪≫ A.mapNatIso (atRight y)

lemma actPoint_naturality {A B : Cell C} (f : A ⟶ B) :
    actMap f (𝟙 (point y)) ≫ (actPoint y B).hom =
    (actPoint y A).hom ≫ mapMap _ f := by
  unfold actMap
  simp only [actPoint, Iso.trans_hom, Category.assoc]
  rw [tensorSingleRight_naturality_assoc]
  simp [mapTrans_naturality]

def constantIso (x y : 𝟙_ C ⟶ U) (n : ℕ) (A : Cell C) :
    obj x n (A.map (atPt y)) ≅ A ⊗ path x y n :=
  (asIso (map x n (actPoint y A).inv)) ≪≫ actIso x n A (point y)

lemma constantIso_hom :
    (constantIso x y n A).hom = map x n (actPoint y A).inv ≫ (actIso x n A (point y)).hom :=
  rfl

@[reassoc] lemma constantIso_naturality {A B : Cell C} (f : A ⟶ B) :
    map x n (mapMap (atPt y) f) ≫ (constantIso x y n B).hom =
      (constantIso x y n A).hom ≫ f ▷ path x y n := by
  have h : mapMap (atPt y) f ≫ (actPoint y B).inv =
      (actPoint y A).inv ≫ actMap f (𝟙 (point y)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← actPoint_naturality]; simp
  rw [constantIso_hom, ← Category.assoc, ← map_comp, h, map_comp,
    Category.assoc, actIso_naturality, map_id, tensorHom_id, constantIso_hom, Category.assoc]

@[reassoc] lemma constantIso_project {m} (h : m ≤ n) :
    project x h (A.map (atPt y)) ≫ (constantIso x y m A).hom =
      (constantIso x y n A).hom ≫ A ◁ project x h (point y) := by
  simp only [constantIso_hom, Category.assoc]
  rw [← actIso_project, map_project_assoc]

end OAI.NumberTheory.Transcendence.Curves.Cobar
