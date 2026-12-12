module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.TensorCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Monoidal
public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Verdier
public import OAI.NumberTheory.Transcendence.Curves.DG.Tensor
import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensor structure of V

Adapts the code in `OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal`.

Under the hypothesis `V.TensorRel k`, the functor Q is strict monoidal by design; tensoring is exact
(triangulated) in both variables.

Also starts a simp set for reducing V expressions to cells.
Use `simp +instances only [v_cells]` (the lemmas may conflict with
regular simp; `+instances` not always needed, but recommended especially
for goals involving shifts). This often takes a goal in V built from
morphisms coming from cells to a goal of the form
`(Q k).map ... = (Q k).map ...`, after which one can continue e.g.
`refine congrArg (Q k).map ?_` (if already equal on cells).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.V

open CategoryTheory MonoidalCategory

variable {C₀ : Type*} [Category* C₀] {k : Cell C₀ → Prop}
variable {A B C D : Cell C₀}

namespace CellSimp

variable (X Y : V k)

@[v_cells] lemma id : 𝟙 X = (Q k).map (𝟙 X.cell) := ((Q k).map_id _).symm

@[v_cells] lemma zero :
    (0 : X ⟶ Y) = (Q k).map (0 : X.cell ⟶ Y.cell) := ((Q k).map_zero ..).symm

@[v_cells] lemma comp (f : A ⟶ B) (g : B ⟶ C) :
    (Q k).map f ≫ (Q k).map g = (Q k).map (f ≫ g) :=
  ((Q k).map_comp ..).symm

attribute [v_cells] cell_Q_obj

-- Don't discriminate on objects (e.g. A = X.cell).
set_option quotPrecheck false in
local notation "H" => (no_index ((Q k).obj A) ⟶ no_index ((Q k).obj B))

@[v_cells] lemma add (f g : A ⟶ B) :
    @HAdd.hAdd H H H _ ((Q k).map f) ((Q k).map g) = (Q k).map (f + g) :=
  ((Q k).map_add).symm

@[v_cells] lemma sub (f g : A ⟶ B) :
    @HSub.hSub H H H _ ((Q k).map f) ((Q k).map g) = (Q k).map (f - g) :=
  ((Q k).map_sub).symm

@[v_cells] lemma neg (f : A ⟶ B) :
    @Neg.neg H _ ((Q k).map f) = (Q k).map (-f) :=
  ((Q k).map_neg).symm

@[v_cells] lemma nsmul (f : A ⟶ B) (n : ℕ) :
    @HSMul.hSMul _ H H _ n ((Q k).map f) = (Q k).map (n • f) :=
  ((Q k).map_nsmul ..).symm

@[v_cells] lemma zsmul (f : A ⟶ B) (n : ℤ) :
    @HSMul.hSMul _ H H _ n ((Q k).map f) = (Q k).map (n • f) :=
  ((Q k).map_zsmul ..).symm

attribute [v_cells] shift_obj shift_Q_map shiftZero_hom shiftZero_inv
    shiftAdd_hom shiftAdd_inv Q_commShift_hom Q_commShift_inv
    dgLift_obj dgLift_map dgLift_commShift_hom dgLift_commShift_inv
    Cell.shiftFunctor_obj Cell.shiftFunctor_map

end CellSimp

/-! ## Monoidal structure -/

variable [MonoidalCategory C₀]

/-- The hypothesis needed for tensor product to descend. -/
class TensorRel (k : Cell C₀ → Prop) : Prop where
  rel_right (A B : Cell C₀) : k A → Null k (A ⊗ B)

variable [SymmetricCategory C₀] [TensorRel k]

open Cell in
lemma admissible_tensorLeft (k : Cell C₀ → Prop) [TensorRel k] (A : Cell C₀) :
    DGAdmissible k k (tensorLeftDG (tensor C₀) A) :=
  dgAdmissible _ (fun B b => Thick.of_iso (β_ A B) (TensorRel.rel_right _ _ b))

omit [SymmetricCategory C₀] in
open Cell in
lemma admissible_tensorRight (k : Cell C₀ → Prop) [TensorRel k] (B : Cell C₀) :
    DGAdmissible k k (tensorRightDG (tensor C₀) B) :=
  dgAdmissible _ (fun A a => TensorRel.rel_right A B a)

namespace TensorAux

@[implicit_reducible]
def left (X : V k) : V k ⥤ V k :=
  dgLift _ (admissible_tensorLeft k X.cell)

@[implicit_reducible]
def right (Y : V k) : V k ⥤ V k :=
  dgLift _ (admissible_tensorRight k Y.cell)

instance : MonoidalCategoryStruct (V k) where
  tensorObj X Y := (Q k).obj (X.cell ⊗ Y.cell)
  whiskerLeft X := (left X).map
  whiskerRight f Y := (right Y).map f
  tensorUnit := (Q k).obj (𝟙_ _)
  associator X Y Z := (Q k).mapIso (α_ X.cell Y.cell Z.cell)
  leftUnitor X := (Q k).mapIso (λ_ X.cell)
  rightUnitor X := (Q k).mapIso (ρ_ X.cell)

end TensorAux

section

variable (X Y Z : V k)

@[simp] lemma cell_tensor : (X ⊗ Y).cell = X.cell ⊗ Y.cell := rfl

@[simp] lemma cell_unit : (𝟙_ (V k)).cell = 𝟙_ _ := rfl

@[v_cells] lemma tensor_obj : X ⊗ Y = (Q k).obj (X.cell ⊗ Y.cell) := rfl

lemma tensor_Q_obj : (Q k).obj A ⊗ (Q k).obj B = (Q k).obj (A ⊗ B) := rfl

@[v_cells] lemma unit_obj : 𝟙_ (V k) = (Q k).obj (𝟙_ _) := rfl

@[v_cells] lemma whiskerLeft_Q_map (g : A ⟶ B) :
    X ◁ (Q k).map g = (Q k).map (X.cell ◁ g) := by
  refine (dgLift_map _ (admissible_tensorLeft k X.cell) g).trans ?_
  rw [Cell.tensorLeftDG_mapHom]
  rfl

@[v_cells] lemma whiskerRight_Q_map (f : A ⟶ B) (Y : V k) :
    (Q k).map f ▷ Y = (Q k).map (f ▷ Y.cell) :=
  dgLift_map _ (admissible_tensorRight k Y.cell) f

lemma tensorHom_aux {X' Y' : V k} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = f ▷ Y ≫ X' ◁ g := rfl

@[v_cells] lemma tensor_Q_map (f : A ⟶ B) (g : C ⟶ D) :
    (Q k).map f ⊗ₘ (Q k).map g = (Q k).map (f ⊗ₘ g) := by
  rw [tensorHom_aux, MonoidalCategory.tensorHom_def]
  simp only [v_cells]

@[v_cells] lemma associator_hom :
    (α_ X Y Z).hom = (Q k).map (α_ X.cell Y.cell Z.cell).hom := rfl

@[v_cells] lemma leftUnitor_hom :
    (λ_ X).hom = (Q k).map (λ_ X.cell).hom := rfl

@[v_cells] lemma rightUnitor_hom :
    (ρ_ X).hom = (Q k).map (ρ_ X.cell).hom := rfl

@[v_cells] lemma associator_inv :
    (α_ X Y Z).inv = (Q k).map (α_ X.cell Y.cell Z.cell).inv := rfl

@[v_cells] lemma leftUnitor_inv :
    (λ_ X).inv = (Q k).map (λ_ X.cell).inv := rfl

@[v_cells] lemma rightUnitor_inv :
    (ρ_ X).inv = (Q k).map (ρ_ X.cell).inv := rfl

end

namespace TensorAux

variable {X Y Z X' Y' Z' : V k}

lemma left_obj : (left X).obj Y = X ⊗ Y := rfl
lemma right_obj : (right Y).obj X = X ⊗ Y := rfl
lemma left_map (g : Y ⟶ Y') : (left X).map g = X ◁ g := rfl
lemma right_map (f : X ⟶ X') : (right Y).map f = f ▷ Y := rfl

attribute [local v_cells] left_obj right_obj left_map right_map
  Cell.functor_comp_obj Functor.comp_map Cell.functor_id_obj Functor.id_map

lemma left_id : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := (left X).map_id Y
lemma right_id : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := (right Y).map_id X

lemma left_comp (X : V k) (g : Y ⟶ Y') (h : Y' ⟶ Z') :
    X ◁ (g ≫ h) = X ◁ g ≫ X ◁ h := (left X).map_comp g h

lemma right_comp (f : X ⟶ X') (g : X' ⟶ Y) (Z : V k) :
    (f ≫ g) ▷ Z = f ▷ Z ≫ g ▷ Z := (right Z).map_comp f g

@[reassoc] lemma exchange (f : X ⟶ X') (g : Y ⟶ Y') :
    X ◁ g ≫ f ▷ Y' = f ▷ Y ≫ X' ◁ g := by
  refine naturality (left X) (left X') (fun Z => f ▷ Z) ?_ g
  intro A B g
  symm
  refine naturality (right ((Q k).obj A)) (right ((Q k).obj B))
    (fun Z => Z ◁ (Q k).map g) ?_ f
  intro C D f
  simp only [v_cells]
  rw [whisker_exchange]

@[reassoc] lemma α_left (f : X ⟶ X') :
    f ▷ Y ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ f ▷ (Y ⊗ Z) := by
  refine naturality (right Y ⋙ right Z) (right (Y ⊗ Z)) (fun U => (α_ U Y Z).hom) ?_ f
  intro A B f
  simp only [v_cells]
  rw [associator_naturality_left]

@[reassoc] lemma α_middle (g : Y ⟶ Y') :
    (X ◁ g) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ g ▷ Z := by
  refine naturality (left X ⋙ right Z) (right Z ⋙ left X) (fun U => (α_ X U Z).hom) ?_ g
  intro A B g
  simp only [v_cells]
  rw [associator_naturality_middle]

lemma α_right (h : Z ⟶ Z') :
    (X ⊗ Y) ◁ h ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ Y ◁ h := by
  refine naturality (left (X ⊗ Y)) (left Y ⋙ left X) (fun U => (α_ X Y U).hom) ?_ h
  intro A B h
  simp only [v_cells]
  rw [associator_naturality_right]

instance : MonoidalCategory (V k) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := by rw [tensorHom_aux, right_id, left_id, Category.id_comp]
  tensorHom_comp_tensorHom _ _ _ _ := by
    simp only [tensorHom_aux, right_comp, left_comp, Category.assoc]
    rw [exchange_assoc]
  whiskerLeft_id _ _ := left_id
  id_whiskerRight _ _ := right_id
  associator_naturality _ _ _ := by
    simp only [tensorHom_aux, right_comp, left_comp, Category.assoc]
    rw [α_right, α_middle_assoc, α_left_assoc]
  leftUnitor_naturality f := by
    refine naturality (left (𝟙_ _)) (𝟭 _) (fun U => (λ_ U).hom) ?_ f
    intro A B f
    simp only [v_cells]
    rw [leftUnitor_naturality]
  rightUnitor_naturality f := by
    refine naturality (right (𝟙_ _)) (𝟭 _) (fun U => (ρ_ U).hom) ?_ f
    intro A B f
    simp only [v_cells]
    rw [rightUnitor_naturality]
  pentagon _ _ _ _ := by simp only [v_cells]; rw [pentagon]
  triangle _ _ := by simp only [v_cells]; rw [MonoidalCategory.triangle]

attribute [v_cells] Functor.mapIso_hom Functor.mapIso_inv
    Iso.refl_hom Iso.refl_inv Iso.trans_hom Iso.trans_inv Iso.symm_hom Iso.symm_inv

instance : BraidedCategory (V k) where
  braiding X Y := (Q k).mapIso (β_ X.cell Y.cell)
  braiding_naturality_left f Y := by
    refine naturality (right Y) (left Y) (fun U => (Q k).map (β_ U.cell Y.cell).hom) ?_ f
    intro A B f
    simp only [v_cells]
    rw [BraidedCategory.braiding_naturality_left]
  braiding_naturality_right X _ _ g := by
    refine naturality (left X) (right X) (fun U => (Q k).map (β_ X.cell U.cell).hom) ?_ g
    intro A B g
    simp only [v_cells]
    rw [BraidedCategory.braiding_naturality_right]
  hexagon_forward _ _ _ := by simp only [v_cells]; rw [BraidedCategory.hexagon_forward]
  hexagon_reverse _ _ _ := by simp only [v_cells]; rw [BraidedCategory.hexagon_reverse]

end TensorAux

variable (X Y : V k)

@[v_cells] lemma braiding_hom :
    (β_ X Y).hom = (Q k).map (β_ X.cell Y.cell).hom := rfl

@[v_cells] lemma braiding_inv :
    (β_ X Y).inv = (Q k).map (β_ X.cell Y.cell).inv := rfl

instance : SymmetricCategory (V k) where
  symmetry _ _ := by simp only [v_cells]; rw [SymmetricCategory.symmetry]

instance : (Q k).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left _ _ := by simp only [v_cells]; simp
    μIso_hom_natural_right _ _ := by simp only [v_cells]; simp
    associativity _ _ _ := by simp only [v_cells]; simp
    left_unitality _ := by simp only [v_cells]; simp
    right_unitality _ := by simp only [v_cells]; simp
  }

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[v_cells] lemma Q_ε : ε (Q k) = 𝟙 ((Q k).obj (𝟙_ _)) := rfl
@[v_cells] lemma Q_η : η (Q k) = 𝟙 ((Q k).obj (𝟙_ _)) := rfl
@[v_cells] lemma Q_μ : μ (Q k) A B = 𝟙 ((Q k).obj (A ⊗ B)) := rfl
@[v_cells] lemma Q_δ : δ (Q k) A B = 𝟙 ((Q k).obj (A ⊗ B)) := rfl

instance : (Q k).Braided where
  braided _ _ := by simp only [v_cells]; simp

/-! ## Triangulated tensor functors -/

instance : (tensorLeft X).CommShift ℤ := by
  change (dgLift _ (admissible_tensorLeft k X.cell)).CommShift ℤ
  infer_instance

instance : (tensorRight Y).CommShift ℤ := by
  change (dgLift _ (admissible_tensorRight k Y.cell)).CommShift ℤ
  infer_instance

instance : (tensorLeft X).IsTriangulated := by
  change (dgLift _ (admissible_tensorLeft k X.cell)).IsTriangulated
  infer_instance

instance : (tensorRight Y).IsTriangulated := by
  change (dgLift _ (admissible_tensorRight k Y.cell)).IsTriangulated
  infer_instance

instance : MonoidalPreadditive (V k) where
  whiskerLeft_zero := (tensorLeft _).map_zero ..
  zero_whiskerRight := (tensorRight _).map_zero ..
  whiskerLeft_add _ _ := (tensorLeft _).map_add
  add_whiskerRight _ _ := (tensorRight _).map_add

instance : MonoidalLinear ℚ (V k) where
  whiskerLeft_smul _ _ _ _ _ := (tensorLeft _).map_smul ..
  smul_whiskerRight _ _ _ _ _ := (tensorRight _).map_smul ..

end OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.V

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.V

open CategoryTheory MonoidalCategory

variable {C₀ : Type*} [Category* C₀] {k : Cell C₀ → Prop}

open scoped CategoryTheory.Prod in
/-- Naturality test in two variables. -/
lemma naturality₂ {D : Type*} [Category* D] (F G : V k × V k ⥤ D)
    (a : ∀ X Y, F.obj (X,Y) ⟶ G.obj (X,Y))
    (h : ∀ {A B C E} (f : A ⟶ B) (g : C ⟶ E),
      F.map ((Q k).map f ×ₘ (Q k).map g) ≫ a _ _ =
        a _ _ ≫ G.map ((Q k).map f ×ₘ (Q k).map g))
    {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (f ×ₘ g) ≫ a _ _ = a _ _ ≫ G.map (f ×ₘ g) := by
  obtain ⟨_,rfl⟩ := Q_obj_surjective k X
  obtain ⟨_,rfl⟩ := Q_obj_surjective k Y
  obtain ⟨_,rfl⟩ := Q_obj_surjective k X'
  obtain ⟨_,rfl⟩ := Q_obj_surjective k Y'
  obtain ⟨_,s,b,hs,es⟩ := roof f
  obtain ⟨_,t,c,ht,et⟩ := roof g
  have : IsIso ((Q k).map s ×ₘ (Q k).map t) :=
    (isIso_prod_iff ..).mpr ⟨isIso_Q_map hs,isIso_Q_map ht⟩
  rw [← cancel_epi (F.map ((Q k).map s ×ₘ (Q k).map t)),
    ← Category.assoc, ← Category.assoc, ← F.map_comp, h s t, Category.assoc, ← G.map_comp]
  simpa [es, et] using h b c

/-! ## Tensor-shift isomorphisms -/

variable [MonoidalCategory C₀] [SymmetricCategory C₀] [TensorRel k]

variable (X Y : V k) (m n : ℤ)

def tensorShiftLeft : X⟦n⟧ ⊗ Y ≅ (X ⊗ Y)⟦n⟧ :=
  (Q k).mapIso (Cell.tensorShiftLeft (tensor _) X.cell Y.cell n)

@[v_cells] lemma tensorShiftLeft_hom :
    (tensorShiftLeft X Y n).hom =
      (Q k).map (Cell.tensorShiftLeft (tensor _) X.cell Y.cell n).hom := rfl

@[v_cells] lemma tensorShiftLeft_inv :
    (tensorShiftLeft X Y n).inv =
      (Q k).map (Cell.tensorShiftLeft (tensor _) X.cell Y.cell n).inv := rfl

def tensorShiftRight : X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧ :=
  (Q k).mapIso (Cell.tensorShiftRight (tensor _) X.cell Y.cell n)

@[v_cells] lemma tensorShiftRight_hom :
    (tensorShiftRight X Y n).hom =
      (Q k).map (Cell.tensorShiftRight (tensor _) X.cell Y.cell n).hom := rfl

@[v_cells] lemma tensorShiftRight_inv :
    (tensorShiftRight X Y n).inv =
      (Q k).map (Cell.tensorShiftRight (tensor _) X.cell Y.cell n).inv := rfl

def tensorShift : X⟦m⟧ ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦m+n⟧ :=
  (Q k).mapIso (Cell.tensorShift (tensor _) X.cell Y.cell m n)

@[v_cells] lemma tensorShift_hom :
    (tensorShift X Y m n).hom =
      (Q k).map (Cell.tensorShift (tensor _) X.cell Y.cell m n).hom := rfl

@[v_cells] lemma tensorShift_inv :
    (tensorShift X Y m n).inv =
      (Q k).map (Cell.tensorShift (tensor _) X.cell Y.cell m n).inv := rfl

variable {X Y} {X' Y' : V k}

@[reassoc] lemma tensorShiftLeft_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (f⟦n⟧' ⊗ₘ g) ≫ (tensorShiftLeft X' Y' n).hom =
      (tensorShiftLeft X Y n).hom ≫ (f ⊗ₘ g)⟦n⟧' := by
  refine naturality₂ (k := k) ((shiftFunctor _ n).prod (𝟭 _) ⋙ tensor _)
    (tensor _ ⋙ shiftFunctor _ n) (fun X Y => (tensorShiftLeft X Y n).hom) ?_ f g
  intro A B C D f g
  change (((Q k).map f)⟦n⟧' ⊗ₘ (Q k).map g) ≫ _ = _ ≫ ((Q k).map f ⊗ₘ (Q k).map g)⟦n⟧'
  simp only [v_cells]
  exact congrArg (Q k).map (Cell.tensorShiftLeft_naturality _ _ f g)

@[reassoc] lemma tensorShiftRight_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g⟦n⟧') ≫ (tensorShiftRight X' Y' n).hom =
      (tensorShiftRight X Y n).hom ≫ (f ⊗ₘ g)⟦n⟧' := by
  refine naturality₂ (k := k) ((𝟭 _).prod (shiftFunctor _ n) ⋙ tensor _)
    (tensor _ ⋙ shiftFunctor _ n) (fun X Y => (tensorShiftRight X Y n).hom) ?_ f g
  intro A B C D f g
  change ((Q k).map f ⊗ₘ ((Q k).map g)⟦n⟧') ≫ _ = _ ≫ ((Q k).map f ⊗ₘ (Q k).map g)⟦n⟧'
  simp only [v_cells]
  exact congrArg (Q k).map (Cell.tensorShiftRight_naturality _ _ f g)

@[reassoc] lemma tensorShift_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (f⟦m⟧' ⊗ₘ g⟦n⟧') ≫ (tensorShift X' Y' m n).hom =
      (tensorShift X Y m n).hom ≫ (f ⊗ₘ g)⟦m+n⟧' := by
  refine naturality₂ (k := k) ((shiftFunctor _ m).prod (shiftFunctor _ n) ⋙ tensor _)
    (tensor _ ⋙ shiftFunctor _ (m+n)) (fun X Y => (tensorShift X Y m n).hom) ?_ f g
  intro A B C D f g
  change (((Q k).map f)⟦m⟧' ⊗ₘ ((Q k).map g)⟦n⟧') ≫ _ =
    _ ≫ ((Q k).map f ⊗ₘ (Q k).map g)⟦m+n⟧'
  simp only [v_cells]
  exact congrArg (Q k).map (Cell.tensorShift_naturality _ _ _ f g)

variable (X Y)

lemma tensorShift_comm :
    Cx.sign (m*n) • (tensorShift X Y m n).hom =
      (tensorShiftRight (X⟦m⟧) Y n).hom ≫
        (tensorShiftLeft X Y m).hom⟦n⟧' ≫
        (shiftFunctorAdd _ m n).inv.app (X ⊗ Y) := by
  simp +instances only [v_cells]
  exact congrArg (Q k).map (Cell.tensorShift_comm (tensor _) ..)

variable (r : ℤ) (e : m + n = r)

omit [MonoidalCategory C₀] [SymmetricCategory C₀] [TensorRel k] in
@[v_cells] lemma shiftAdd'_hom :
    (shiftFunctorAdd' _ m n r e).hom.app X = (Q k).map (X.cell.shiftAddIso' m n r e).hom := by
  subst r
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, shiftAdd_hom]
  rfl

omit [MonoidalCategory C₀] [SymmetricCategory C₀] [TensorRel k] in
@[v_cells] lemma shiftAdd'_inv :
    (shiftFunctorAdd' _ m n r e).inv.app X = (Q k).map (X.cell.shiftAddIso' m n r e).inv := by
  subst r
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd, shiftAdd_inv]
  rfl

lemma tensorShift_hom_eq :
    (tensorShift X Y m n).hom =
      (tensorShiftLeft X (Y⟦n⟧) m).hom ≫
        (tensorShiftRight X Y n).hom⟦m⟧' ≫
        (shiftFunctorAdd' _ n m (m+n) (add_comm ..)).inv.app (X ⊗ Y) := by
  simp only [v_cells]
  rfl

@[v_cells] lemma tensorLeft_obj : (tensorLeft X).obj Y = X ⊗ Y := rfl
@[v_cells] lemma tensorRight_obj : (tensorRight Y).obj X = X ⊗ Y := rfl

@[v_cells] lemma tensorLeft_map (g : Y ⟶ Y') : (tensorLeft X).map g = X ◁ g := rfl
@[v_cells] lemma tensorRight_map (f : X ⟶ X') : (tensorRight Y).map f = f ▷ Y := rfl

attribute [v_cells] Cell.functor_comp_obj Functor.comp_map Cell.functor_id_obj Functor.id_map
  Iso.app_hom Iso.app_inv

@[v_cells] lemma tensorLeft_commShift_hom :
    ((tensorLeft X).commShiftIso n).hom.app Y = (tensorShiftRight X Y n).hom := by
  refine (dgLift_commShift_hom _ (admissible_tensorLeft k X.cell) n).trans ?_
  rw [Cell.tensorLeftDG_shiftIso]
  rfl

@[v_cells] lemma tensorRight_commShift_hom :
    ((tensorRight Y).commShiftIso n).hom.app X = (tensorShiftLeft X Y n).hom := by
  refine (dgLift_commShift_hom _ (admissible_tensorRight k Y.cell) n).trans ?_
  rw [Cell.tensorRightDG_shiftIso]
  rfl

@[v_cells] lemma tensorLeft_commShift_inv :
    ((tensorLeft X).commShiftIso n).inv.app Y = (tensorShiftRight X Y n).inv := by
  refine (dgLift_commShift_inv _ (admissible_tensorLeft k X.cell) n).trans ?_
  rw [Cell.tensorLeftDG_shiftIso]
  rfl

@[v_cells] lemma tensorRight_commShift_inv :
    ((tensorRight Y).commShiftIso n).inv.app X = (tensorShiftLeft X Y n).inv := by
  refine (dgLift_commShift_inv _ (admissible_tensorRight k Y.cell) n).trans ?_
  rw [Cell.tensorRightDG_shiftIso]
  rfl

/-! ## Monoidal descent -/

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [v_cells] lift_obj lift_map lift_commShift_hom lift_commShift_inv liftIso_hom liftIso_inv

variable {D : Type*} [Category* D] [MonoidalCategory D]
  (F : Cell C₀ ⥤ D) (p : (W k).IsInvertedBy F)

section

variable [F.Monoidal] {X Y}

lemma lift_μ_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    ((lift F p).map f ⊗ₘ (lift F p).map g) ≫ μ F X'.cell Y'.cell =
      μ F X.cell Y.cell ≫ (lift F p).map (f ⊗ₘ g) := by
  refine naturality₂ ((lift F p).prod (lift F p) ⋙ tensor _) (tensor _ ⋙ lift F p)
    (fun X Y => μ F X.cell Y.cell) ?_ f g
  intro A B C E f g
  change ((lift F p).map ((Q k).map f) ⊗ₘ (lift F p).map ((Q k).map g)) ≫ μ F B E =
    μ F A C ≫ (lift F p).map ((Q k).map f ⊗ₘ (Q k).map g)
  rw [lift_map, lift_map, tensor_Q_map]
  exact (μ_natural ..).trans (by rw [← lift_map F p])

instance : (lift F p).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Functor.Monoidal.εIso F
  μIso X Y := Functor.Monoidal.μIso F X.cell Y.cell
  μIso_hom_natural_left f X := by simpa using lift_μ_naturality F p f (𝟙 X)
  μIso_hom_natural_right X f := by simpa using lift_μ_naturality F p (𝟙 X) f
  associativity X Y Z := by simp only [v_cells]; exact associativity F ..
  left_unitality X := by simp only [v_cells]; exact left_unitality F ..
  right_unitality X := by simp only [v_cells]; exact right_unitality F ..
}

@[v_cells] lemma lift_ε : ε (lift F p) = ε F := rfl
@[v_cells] lemma lift_η : η (lift F p) = η F := rfl
@[v_cells] lemma lift_μ : μ (lift F p) X Y = μ F X.cell Y.cell := rfl
@[v_cells] lemma lift_δ : δ (lift F p) X Y = δ F X.cell Y.cell := rfl

instance : NatTrans.IsMonoidal (liftIso F p).hom where
  unit := by simp only [Functor.LaxMonoidal.comp_ε, v_cells]; simp
  tensor := by simp only [Functor.LaxMonoidal.comp_μ, v_cells]; simp

end

instance [BraidedCategory D] [F.Braided] : (lift F p).Braided where
  braided X Y := by simp only [v_cells]; exact Functor.LaxBraided.braided (F := F) ..

end OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.V
