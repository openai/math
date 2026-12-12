module

public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Tensor
import OAI.NumberTheory.Transcendence.MixedTate.DA.Admissible

/-!
# Presentation with twist

`Theory C` adds to the class of relations on a site a chosen
cell (typically a Tate twist). We force its self-braiding to be
the identity, and force the relations to be a tensor ideal.
This gives the category `Theory.eff`, before tensor-inverting
the twist. We will subsequently invert it.

* `V.map`: functor between Verdier presentations induced by a
  functor between the sites.
* `Theory.Recipe` for such a functor between theories, with
  a chosen identification of twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives

open CategoryTheory Limits MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D]
variable {A B : Cell C}

namespace V

variable {k : Cell C → Prop} {l : Cell D → Prop}

abbrev Admits (k : Cell C → Prop) (l : Cell D → Prop) (F : C ⥤ D) :=
  DGAdmissible k l (Cell.mapDG F)

lemma admits (F : C ⥤ D) (t : ∀ A, k A → Null l (A.map F)) : Admits k l F :=
  dgAdmissible _ t

variable (F : C ⥤ D) (h : Admits k l F)

lemma map_null (h : Admits k l F) (x : Null k A) : Null l (A.map F) :=
  dg_null _ h x

lemma map_W (h : Admits k l F) (f : A ⟶ B) (x : W k f) : W l (Cell.mapMap F f) :=
  dg_w _ h f x

@[implicit_reducible] def map (h : Admits k l F) : V k ⥤ V l := dgLift _ h

instance : (map F h).CommShift ℤ := by unfold map; infer_instance
instance : (map F h).IsTriangulated := inferInstanceAs (dgLift (Cell.mapDG F) h).IsTriangulated

variable (X Y : V k)

@[v_cells] lemma map_obj : (map F h).obj X = (Q l).obj (X.cell.map F) := rfl

@[v_cells] lemma map_map (f : A ⟶ B) :
    (map F h).map ((Q k).map f) = (Q l).map (Cell.mapMap F f) :=
  dgLift_map _ h _

@[v_cells] lemma map_commShift_hom (n : ℤ) :
    ((map F h).commShiftIso n).hom.app X = (Q l).map (X.cell.mapShiftIso F n).hom := by
  refine (dgLift_commShift_hom _ h n).trans ?_
  rw [Cell.mapDG_shiftIso]

@[v_cells] lemma map_commShift_inv (n : ℤ) :
    ((map F h).commShiftIso n).inv.app X = (Q l).map (X.cell.mapShiftIso F n).inv := by
  refine (dgLift_commShift_inv _ h n).trans ?_
  rw [Cell.mapDG_shiftIso]

section

variable [MonoidalCategory C] [SymmetricCategory C] [TensorRel k]
  [MonoidalCategory D] [SymmetricCategory D] [TensorRel l] [F.Braided]

instance : (map F h).Braided :=
  instBraidedLiftOfCell (Cell.mapFunctor F ⋙ Q l) (dg_inverts (Cell.mapDG F) h)

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[v_cells] lemma map_ε : ε (map F h) = (Q l).map (Cell.mapUnit F).hom :=
  Category.id_comp ((Q l).map (Cell.mapUnit F).hom)

@[v_cells] lemma map_μ : μ (map F h) X Y = (Q l).map (Cell.mapMu F X.cell Y.cell).hom :=
  Category.id_comp ((Q l).map (Cell.mapMu F X.cell Y.cell).hom)

@[v_cells] lemma map_η : η (map F h) = (Q l).map (Cell.mapUnit F).inv :=
  Category.comp_id ((Q l).map (Cell.mapUnit F).inv)

@[v_cells] lemma map_δ : δ (map F h) X Y = (Q l).map (Cell.mapMu F X.cell Y.cell).inv :=
  Category.comp_id ((Q l).map (Cell.mapMu F X.cell Y.cell).inv)

end
end V

/-- Self-braiding is the identity. -/
def EvenObj [MonoidalCategory D] [BraidedCategory D] (X : D) : Prop :=
  (β_ X X).hom = 𝟙 _

section
variable [MonoidalCategory D] [BraidedCategory D] {X Y : D}

lemma EvenObj.ofIso (e : X ≅ Y) (h : EvenObj X) : EvenObj Y := by
  unfold EvenObj at *
  rw [← cancel_epi (e.hom ⊗ₘ e.hom), BraidedCategory.braiding_naturality, h,
    Category.id_comp, Category.comp_id]

lemma EvenObj.map [MonoidalCategory C] [BraidedCategory C] {A : C} (F : C ⥤ D)
    [F.Braided] (h : EvenObj A) : EvenObj (F.obj A) := by
  unfold EvenObj at *
  rw [← cancel_mono (Functor.LaxMonoidal.μ F A A), ← Functor.LaxBraided.braided,
    h, F.map_id, Category.id_comp, Category.comp_id]
end

/-- Relations with distinguished cell `twist`. -/
structure Theory (C : Type*) [Category* C] where
  rel : Cell C → Prop
  twist : Cell C

namespace Theory

variable (t : Theory C) [MonoidalCategory C] [SymmetricCategory C]

inductive Relations : Cell C → Prop
  | of {A : Cell C} (x : t.rel A) : Relations A
  | plus : Relations (Cell.cone (𝟙 _ + (β_ t.twist t.twist).hom))
  | right {A : Cell C} (x : Relations A) (B : Cell C) : Relations (A ⊗ B)

instance : V.TensorRel t.Relations := ⟨fun _ _ x => V.null_of (.right x _)⟩

abbrev Null := V.Null t.Relations
abbrev weak := V.W t.Relations
abbrev eff := V t.Relations
abbrev qe := Q t.Relations

lemma rel_null (x : t.rel A) : t.Null A := V.null_of (.of x)
lemma rel_isZero (x : t.rel A) : IsZero (t.qe.obj A) := V.isZero_of (.of x)

lemma even : EvenObj (t.qe.obj t.twist) := by
  let s := (β_ t.twist t.twist).hom
  have : IsIso (t.qe.map (𝟙 _ + s)) := V.isIso_Q_map (V.null_of .plus)
  unfold EvenObj
  rw [V.braiding_hom]
  change t.qe.map s = 𝟙 _
  rw [← cancel_mono (t.qe.map (𝟙 _ + s)), Category.id_comp, ← t.qe.map_comp,
    Preadditive.comp_add, Category.comp_id,
    show s ≫ s = 𝟙 _ from SymmetricCategory.symmetry .., add_comm]

section

variable [MonoidalCategory D] [BraidedCategory D]
  [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [Linear ℚ D] [MonoidalPreadditive D]
  {F : Cell C ⥤ D} [F.CommShift ℤ] [F.Braided]

lemma relations_isZero (h : Cell.ExactCell F)
    (r : ∀ A, t.rel A → IsZero (F.obj A)) (e : EvenObj (F.obj t.twist)) :
    ∀ A, t.Relations A → IsZero (F.obj A) := by
  intro A x
  induction x with
  | of x => exact r _ x
  | right _ B ih =>
      exact ((Functor.Monoidal.μIso F _ B).isZero_iff).mp
        ((tensorRight _).map_isZero ih)
  | plus =>
      have := h.additive
      have β : F.map (β_ t.twist t.twist).hom = 𝟙 _ := by
        rw [← cancel_epi (Functor.LaxMonoidal.μ F t.twist t.twist), Functor.LaxBraided.braided,
          e, Category.id_comp, Category.comp_id]
      rw [h.cone_iso, F.map_add, F.map_id, β]
      simpa only [two_smul] using V.ratIso (by decide : 2 ≠ 0) (F.obj (t.twist ⊗ t.twist))

lemma inverts (h : Cell.ExactCell F)
    (r : ∀ A, t.rel A → IsZero (F.obj A)) (e : EvenObj (F.obj t.twist)) :
    t.weak.IsInvertedBy F :=
  V.inverts h (t.relations_isZero h r e)

end

variable [MonoidalCategory D] [SymmetricCategory D]

lemma admits {l : Cell D → Prop} [V.TensorRel l] (F : C ⥤ D) [F.Braided]
    (r : ∀ A, t.rel A → V.Null l (A.map F))
    (e : EvenObj ((Q l).obj (t.twist.map F))) : V.Admits t.Relations l F := by
  let : ((Cell.mapDG F).functor ⋙ Q l).Braided :=
    inferInstanceAs (Cell.mapFunctor F ⋙ Q l).Braided
  apply V.admits
  intro X x
  exact V.isZero_Q_iff.mp (t.relations_isZero
    (V.exactCell_Q (k := l) |>.dg (Cell.mapDG F))
    (fun A a => V.isZero_Q_iff.mpr (r A a)) e X x)

/-- A recipe to map theories using a braided functor `F` between the sites. -/
structure Recipe (u : Theory D) (F : C ⥤ D) where
  rel : ∀ A, t.rel A → u.Null (A.map F)
  twist : u.qe.obj (t.twist.map F) ≅ u.qe.obj u.twist

variable {t} {u : Theory D} {F : C ⥤ D} [F.Braided]

lemma Recipe.admits (r : Recipe t u F) : V.Admits t.Relations u.Relations F :=
  t.admits F r.rel (u.even.ofIso r.twist.symm)

abbrev Recipe.mapE (r : Recipe t u F) : t.eff ⥤ u.eff := V.map F r.admits

variable (t)

lemma null_imp_raw [V.TensorRel t.rel] (e : EvenObj ((Q t.rel).obj t.twist)) (h : t.Null A) :
    V.Null t.rel A :=
  V.isZero_Q_iff.mp ((V.exactCell_Q (k := t.rel)).thick_zero
    (V.tests_of V.exactCell_Q (t.relations_isZero V.exactCell_Q (fun _ x => V.isZero_of x) e)) h)

lemma null_of_raw (h : V.Null t.rel A) : t.Null A :=
  V.isZero_Q_iff.mp (V.exactCell_Q.thick_zero
    (V.tests_of V.exactCell_Q (fun _ x => t.rel_isZero x)) h)

end Theory

namespace V

variable [MonoidalCategory C] {k : Cell C → Prop}

lemma tensorRel_of_single (r : ∀ A, k A → ∀ X, Null k (A ⊗ Cell.single X)) :
    TensorRel k :=
  ⟨fun A B a =>
    (Cell.tensorLeftDG (tensor C) A).thick_all (fun X => r A a X) B⟩

lemma tensorRel_of_map (r : ∀ A, k A → ∀ X, Null k (A.map (tensorRight X))) :
    TensorRel k := by
  apply tensorRel_of_single
  intro A a X
  let e : Prod.sectL C X ⋙ tensor C ≅ tensorRight X :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      change (f ⊗ₘ 𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ X
      simp)
  exact Cell.Thick.of_iso (Cell.tensorSingleRight .. ≪≫ A.mapNatIso e) (r A a X)

variable [SymmetricCategory C] [TensorRel k]

omit [SymmetricCategory C] in
lemma null_tensor (x : Null k A) (B : Cell C) : Null k (A ⊗ B) :=
  dg_null _ (admissible_tensorRight _ B) x

lemma tensor_null (A : Cell C) (x : Null k B) : Null k (A ⊗ B) :=
  dg_null _ (admissible_tensorLeft _ A) x

omit [SymmetricCategory C] in
lemma W_whiskerRight {f : A ⟶ B} (x : W k f) (Y : Cell C) : W k (f ▷ Y) :=
  dg_w _ (admissible_tensorRight _ Y) f x

lemma W_whiskerLeft (X : Cell C) {f : A ⟶ B} (x : W k f) : W k (X ◁ f) := by
  change W k (((Q k).obj X).cell ◁ f)
  rw [← iso_Q_iff, ← whiskerLeft_Q_map (X := (Q k).obj X)]
  have := isIso_Q_map x
  infer_instance

end V

end OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives
