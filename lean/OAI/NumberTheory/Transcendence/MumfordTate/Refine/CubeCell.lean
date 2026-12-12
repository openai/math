module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeBase
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map

import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free

/-! # Cells of cubes

* `Cube.cell X`.
* `punctCell X`, `aug X`, `augIso`.
* `splitIso` splitting along one axis.
* Comparison `toPair X j h` with two-term cell if singleton legs factor
  through a subobject.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

variable {C D : Type*} [Category* C] [Category* D]

namespace Cube
open ZArrow

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable (X : Cube ι ⥤ C) {Y Z : Cube ι ⥤ C}

/-- Alternating complex associated to a cube:
the origin is in degree 0 and the terminal (singleton to origin)
differentials have positive sign. -/
@[implicit_reducible] def cell : Cell C :=
  (baseCell ι).map X

@[simp] lemma cell_ι : (cell X).ι = Cube ι := rfl
@[simp] lemma cell_deg (a) : (cell X).deg a = (a : Cube ι).unop.card := rfl
@[simp] lemma cell_X (a) : (cell X).X a = X.obj a := rfl
@[simp] lemma cell_d (a b) : (cell X).d a b = mapZ X (d a b) := rfl

variable {X} in
def cellMap (τ : X ⟶ Y) : cell X ⟶ cell Y :=
  (baseCell ι).mapTrans τ

variable {X} in
lemma cellMap_spot (τ : X ⟶ Y) (a) : (cellMap τ).Spot a a (of (τ.app a)) :=
  (baseCell ι).mapTrans_spot τ a

@[simp] lemma cellMap_id : cellMap (𝟙 X) = 𝟙 _ := (baseCell ι).mapTrans_id _

variable {X} in
@[simp] lemma cellMap_comp (τ : X ⟶ Y) (υ : Y ⟶ Z) :
    cellMap (τ ≫ υ) = cellMap τ ≫ cellMap υ :=
  (baseCell ι).mapTrans_comp τ υ

variable {X} in
instance (τ : X ⟶ Y) [IsIso τ] : IsIso (cellMap τ) :=
  inferInstanceAs (IsIso ((baseCell ι).mapTrans τ))

def cellMapIso (F : C ⥤ D) : cell (X ⋙ F) ≅ (cell X).map F :=
  (baseCell ι).mapCompIso X F

lemma cellMapIso_spot (F : C ⥤ D) (a) : (cellMapIso X F).hom.Spot a a (of (𝟙 _)) :=
  (baseCell ι).mapCompIso_hom_spot X F a

/-- The cell with origin removed, shifted. -/
@[implicit_reducible] def punctCell : Cell C :=
  (punctBase ι).map X

@[simp] lemma punctCell_ι : (punctCell X).ι = Punct ι := rfl
@[simp] lemma punctCell_deg (a : Punct ι) :
    (punctCell X).deg a = (a.val.unop.card : ℤ) - 1 := rfl
@[simp] lemma punctCell_X (a : Punct ι) : (punctCell X).X a = X.obj a.val := rfl
@[simp] lemma punctCell_d (a b : Punct ι) :
    (punctCell X).d a b = - mapZ X (d a.val b.val) := mapZ_neg ..

variable {X} in
def punctCellMap (τ : X ⟶ Y) : punctCell X ⟶ punctCell Y :=
  (punctBase ι).mapTrans τ

variable {X} in
lemma punctCellMap_spot (τ : X ⟶ Y) (a : Punct ι) : (punctCellMap τ).Spot a a (of (τ.app a.val)) :=
  (punctBase ι).mapTrans_spot τ a

@[simp] lemma punctCellMap_id : punctCellMap (𝟙 X) = 𝟙 _ := (punctBase ι).mapTrans_id _

variable {X} in
@[simp] lemma punctCellMap_comp (τ : X ⟶ Y) (υ : Y ⟶ Z) :
    punctCellMap (τ ≫ υ) = punctCellMap τ ≫ punctCellMap υ :=
  (punctBase ι).mapTrans_comp τ υ

variable {X} in
instance (τ : X ⟶ Y) [IsIso τ] : IsIso (punctCellMap τ) :=
  inferInstanceAs (IsIso ((punctBase ι).mapTrans τ))

def punctCellMapIso (F : C ⥤ D) : punctCell (X ⋙ F) ≅ (punctCell X).map F :=
  (punctBase ι).mapCompIso X F

lemma punctCellMapIso_spot (F : C ⥤ D) (a : Punct ι) : (punctCellMapIso X F).hom.Spot a a (of (𝟙 _)) :=
  (punctBase ι).mapCompIso_hom_spot X F a

def aug : punctCell X ⟶ Cell.single (X.obj empty) :=
  Cell.mapMap X (augBase ι) ≫ (Cell.mapSingleIso X empty).hom

@[simp] lemma aug_f (a : Punct ι) (u : Unit) :
    (aug X).f a u = mapZ X (d a.val empty) := by
  simp [aug, Cell.comp_f]

variable {X} in
@[reassoc] lemma aug_nat (τ : X ⟶ Y) :
    aug X ≫ Cell.singleMap (τ.app empty) = punctCellMap τ ≫ aug Y := by
  simp [aug, punctCellMap, ← Cell.mapSingleIso_trans, Cell.mapTrans_naturality_assoc]

variable {X} in
lemma punctCellMap_isIso (τ : X ⟶ Y)
    (h : ∀ a : Punct ι, IsIso (τ.app a.val)) : IsIso (punctCellMap τ) := by
  let e : punctCell X ≅ punctCell Y :=
    Cell.diagIso (Equiv.refl _) (fun a : Punct ι ↦ of (τ.app a.val))
      (fun a ↦ of (@inv _ _ _ _ _ (h a)))
      (fun _ ↦ rfl)
      (fun i j ↦ (naturality τ ((punctBase ι).d i j)).symm)
      (by intro a; have := h a; simp) (by intro a; have := h a; simp)
  exact e.isIso_hom

def augIso : Cell.cone (aug X) ≅ cell X := by
  refine Cell.diagIso punctEquiv
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun _ ↦ of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (a | a) <;> simp
  · rintro (a | a) (b | b) <;> simp
  · rintro (a | a) <;> simp
  · rintro (a | a) <;> simp

lemma augIso_spot_inl (a : Punct ι) :
    (augIso X).hom.Spot (.inl a) a.val (of (𝟙 _)) :=
  by unfold augIso; apply Cell.diagIso_hom_spot

lemma augIso_spot_inr :
    (augIso X).hom.Spot (.inr ()) empty (of (𝟙 _)) :=
  by unfold augIso; apply Cell.diagIso_hom_spot

/-! ## Axis splitting -/

section split
attribute [local simp] Cell.functor_comp_obj
variable (i : ι)
@[implicit_reducible] def splitEquiv := Equiv.ofBijective _ (split_bijective i)
omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma splitEquiv_inl (a) : splitEquiv i (.inl a) = (upper i).obj a := rfl
omit [LinearOrder ι] [Fintype ι] in
@[simp] lemma splitEquiv_inr (a) : splitEquiv i (.inr a) = (lower i).obj a := rfl

/-- Arrow between the two faces for axis i. -/
def hingeMap : cell (upper i ⋙ X) ⟶ cell (lower i ⋙ X) :=
  cellMap (Functor.whiskerRight (hinge i) X)

variable {i}

omit [Fintype ι] in
lemma d_upper (a b : Cube (Rest i)) :
    twist a • d ((upper i).obj a) ((upper i).obj b) =
      twist b • (-mapZ (upper i) (d a b)) := by
  by_cases h : δ a b = 0
  · have h' : δ ((upper i).obj a) ((upper i).obj b) = 0 := by
      rw [← one_mul (δ ..), ← twist_sq a, mul_assoc, twist_mul_δ_upper, h]
      simp
    simp [d_zero h', d_zero h]
  · let f : a ⟶ b := face (subset_of_δ h)
    rw [d_eq _ _ ((upper i).map f), d_eq _ _ f, ← mul_smul, twist_mul_δ_upper,
        mul_comm (-δ ..), mul_smul, neg_smul, mapZ_zsmul, mapZ_of]

omit [Fintype ι] in
lemma d_lower (a b : Cube (Rest i)) :
    d ((lower i).obj a) ((lower i).obj b) = mapZ (lower i) (d a b) := by
  by_cases h : δ a b = 0
  · rw [d_zero ((δ_lower a b).trans h), d_zero h, mapZ_zero]
  · let f : a ⟶ b := face (subset_of_δ h)
    rw [d_eq _ _ ((lower i).map f), d_eq _ _ f, δ_lower, mapZ_zsmul, mapZ_of]

lemma d_hinge (a b : Cube (Rest i)) :
    twist a • mapZ X (d ((upper i).obj a) ((lower i).obj b)) = (hingeMap X i).f a b := by
  have s : (hingeMap X i).Spot a a (of (X.map ((hinge i).app a))) :=
    cellMap_spot (Functor.whiskerRight (hinge i) X) _
  by_cases h : a = b
  · subst b
    rw [s.eq, d_eq _ _ ((hinge i).app a), δ_upper_lower, ite_eq_left rfl,
      mapZ_zsmul, mapZ_of, ← mul_smul, twist_sq, one_smul]
  · rw [s.off _ (Ne.symm h), d_zero ((δ_upper_lower ..).trans (ite_eq_right h)), mapZ_zero, smul_zero]

variable (i)

/-- Split the cell of the cube along the ith axis as a mapping cone. -/
def splitIso : Cell.cone (hingeMap X i) ≅ cell X := by
  refine Cell.diagIso (splitEquiv i)
    (Sum.rec (fun a ↦ twist a • of (𝟙 _)) (fun _ ↦ of (𝟙 _)))
    (Sum.rec (fun a ↦ twist a • of (𝟙 _)) (fun _ ↦ of (𝟙 _))) ?_ ?_ ?_ ?_
  · rintro (a|a) <;> simp
  · rintro (a|a) (b|b) <;> dsimp +instances <;> simp
    · simpa using congrArg (mapZ X) (d_upper a b)
    · exact d_hinge X a b
    · simp [d_zero (δ_lower_upper a b)]
    · rw [d_lower]
  · rintro (a|a) <;> dsimp +instances <;> simp [← mul_smul]
  · rintro (a|a) <;> dsimp +instances <;> simp [← mul_smul]

lemma splitIso_spot_inl (a) :
    (splitIso X i).hom.Spot (.inl a) ((upper i).obj a) (twist a • of (𝟙 _)) := by
  unfold splitIso; apply Cell.diagIso_hom_spot

lemma splitIso_spot_inr (a) :
    (splitIso X i).hom.Spot (.inr a) ((lower i).obj a) (of (𝟙 _)) := by
  unfold splitIso; apply Cell.diagIso_hom_spot

end split

/-! ## Comparison to a pair -/

lemma post_mono {U V W : C} (j : V ⟶ W) [Mono j] :
    Function.Injective (fun f : U ⟶ℤ V ↦ comp f (of j)) := by
  have he (f : U ⟶ℤ V) : comp f (of j) = FreeAbelianGroup.map (· ≫ j) f := by
    induction f using FreeAbelianGroup.induction_on <;> simp_all [FreeAbelianGroup.map_of_apply]
  intro f g e
  simp only [he] at e
  exact FreeAbelianGroup.map_injective (fun _ _ h ↦ (cancel_mono j).mp h) e

instance {V W : C} (j : V ⟶ W) [Mono j] : Mono (Cell.singleMap j) where
  right_cancellation f g e := by
    ext i ⟨⟩
    apply post_mono j
    simpa [Cell.comp_f] using congrArg (fun h ↦ h.f i ()) e

variable {U V : C}
variable (j : U ⟶ X.obj empty)

/-- Factorization through a common object, usually a fixed subobject. -/
abbrev Factors : Prop :=
  ∀ i, ∃ f : X.obj (one i) ⟶ U, f ≫ j = X.map (stop _)

omit [LinearOrder ι] [Fintype ι] in
lemma Factors.all {X : Cube ι ⥤ C} {j : U ⟶ X.obj empty} (h : Factors X j)
    (a : Punct ι) : ∃ f : X.obj a.val ⟶ U, f ≫ j = X.map (stop _) := by
  obtain ⟨i,hi⟩ := a.prop
  obtain ⟨f,e⟩ := h i
  exact ⟨X.map (tooth hi) ≫ f, by rw [Category.assoc, e, ← X.map_comp]; rfl⟩

variable [Mono j] (h : Factors X j)
include h

lemma exists_augLift : ∃ f : punctCell X ⟶ Cell.single U,
    f ≫ Cell.singleMap j = aug X := by
  choose b hb using Factors.all h
  let f (a : Punct ι) := δ a.val empty • of (b a)
  have hf (a) : comp (f a) (of j) = (aug X).f a () := by
    rw [aug_f, d_eq _ _ (stop a.val), mapZ_zsmul, mapZ_of]
    simp [f,hb]
  refine ⟨⟨fun a _ ↦ f a, ?_, ?_⟩, ?_⟩
  · intro a u hn
    apply post_mono j
    simp only [hf, zero_comp]
    exact (aug X).f_deg a () hn
  · intro a u
    apply post_mono j
    simpa [sum_comp, ZArrow.assoc, hf] using (aug X).comm a ()
  · ext a ⟨⟩
    simpa [Cell.comp_f] using hf a

def augLift : punctCell X ⟶ Cell.single U := (exists_augLift X j h).choose

@[reassoc] lemma augLift_mono :
    augLift X j h ≫ Cell.singleMap j = aug X :=
  (exists_augLift X j h).choose_spec

lemma augLift_f (a : Punct ι) (f : X.obj a.val ⟶ U)
    (e : f ≫ j = X.map (stop _)) :
    (augLift X j h).f a () = δ a.val empty • of f := by
  apply post_mono j
  simpa [Cell.comp_f, d_eq _ _ (stop a.val), e] using
    congrArg (fun g ↦ g.f a ()) (augLift_mono X j h)

/-- The comparison from the cubical cell to the pair. On vertices
it is identity at the origin, factorization at singletons, zero elsewhere. -/
def toPair : cell X ⟶ Cell.pair j :=
  (augIso X).inv ≫ Cell.coneMap _ _ (augLift X j h) (𝟙 _) (by rw [augLift_mono, Category.comp_id])

@[reassoc] lemma augIso_toPair :
    (augIso X).hom ≫ toPair X j h =
      Cell.coneMap _ _ (augLift X j h) (𝟙 _) (by rw [augLift_mono, Category.comp_id]) := by
  simp [toPair]

local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

lemma toPair_empty_inl (u : Unit) : (toPair X j h).f empty (inl₀ u) = 0 := by
  simpa [(augIso_spot_inr X).post] using
    congrArg (fun g ↦ g.f (.inr ()) (.inl ())) (augIso_toPair X j h)

lemma toPair_empty_inr (u : Unit) : (toPair X j h).f empty (inr₀ u) = of (𝟙 _) := by
  simpa [(augIso_spot_inr X).post] using
    congrArg (fun g ↦ g.f (.inr ()) (.inr ())) (augIso_toPair X j h)

lemma toPair_inl (a : Punct ι) (f : X.obj a.val ⟶ U)
    (e : f ≫ j = X.map (stop _)) (u : Unit) :
    (toPair X j h).f a.val (inl₀ u) = δ a.val empty • of f := by
  simpa [(augIso_spot_inl X a).post, augLift_f X j h a f e] using
    congrArg (fun g ↦ g.f (.inl a) (.inl ())) (augIso_toPair X j h)

lemma toPair_one_inl (i : ι) (f : X.obj (one i) ⟶ U)
    (e : f ≫ j = X.map (stop _)) (u : Unit) :
    (toPair X j h).f (one i) (inl₀ u) = of f := by
  simpa using toPair_inl X j h ⟨one i,by simp⟩ f e u

lemma toPair_inr (a : Punct ι) (u : Unit) :
    (toPair X j h).f a.val (inr₀ u) = 0 := by
  simpa [(augIso_spot_inl X a).post] using
    congrArg (fun g ↦ g.f (.inl a) (.inr ())) (augIso_toPair X j h)

omit [LinearOrder ι] [Fintype ι] h in
@[elab_as_elim] lemma empty_or_punct {motive : Cube ι → Prop} (a : Cube ι)
    (he : motive empty) (hp : ∀ a : Punct ι, motive a.val) : motive a := by
  obtain ⟨b | u, rfl⟩ := punctEquiv.surjective a
  · exact hp b
  · exact he

variable {X} in
@[reassoc] lemma toPair_nat (k : V ⟶ Y.obj empty) [Mono k] (h' : Factors Y k)
    (τ : X ⟶ Y) (v : U ⟶ V) (e : v ≫ k = j ≫ τ.app empty) :
    cellMap τ ≫ toPair Y k h' = toPair X j h ≫ Cell.pairMap _ _ v _ e := by
  ext a b
  rw [(cellMap_spot τ a).post, Cell.comp_f]
  induction a using empty_or_punct with
  | he =>
    rcases b with ⟨⟩ | ⟨⟩ <;>
      simp [Fintype.sum_sum_type, Cell.pairMap, toPair_empty_inl, toPair_empty_inr]
  | hp a =>
    obtain ⟨f,ef⟩ := h.all a
    obtain ⟨g,eg⟩ := h'.all a
    have w : τ.app a.val ≫ g = f ≫ v := by
      rw [← cancel_mono k, Category.assoc, eg, Category.assoc, e, ← Category.assoc, ef]
      exact (τ.naturality _).symm
    rcases b with ⟨⟩ | ⟨⟩ <;>
      simp [Fintype.sum_sum_type, Cell.pairMap, toPair_inr, toPair_inl _ _ _ _ _ ef,
        toPair_inl _ _ _ _ _ eg, w]

attribute [local simp] Cell.functor_comp_obj

omit [LinearOrder ι] [Fintype ι] h in
lemma Factors.map {X : Cube ι ⥤ C} {j : U ⟶ X.obj empty} (h : Factors X j)
    (F : C ⥤ D) : Factors (X ⋙ F) (F.map j) := by
  intro i
  obtain ⟨f,e⟩ := h i
  exact ⟨F.map f, by rw [← F.map_comp, e]; rfl⟩

lemma toPair_map (F : C ⥤ D) [Mono (F.map j)] :
    (cellMapIso X F).hom ≫ Cell.mapMap F (toPair X j h) ≫ (Cell.mapPairIso F j).hom =
      toPair (X ⋙ F) (F.map j) (h.map F) := by
  ext a b
  rw [(cellMapIso_spot X F a).post, Cell.mapPairIso_hom]
  induction a using empty_or_punct with
  | he =>
    rcases b with _|_ <;>
      simp [Cell.comp_f, Fintype.sum_sum_type, toPair_empty_inl, toPair_empty_inr]
  | hp a =>
    obtain ⟨f,ef⟩ := h.all a
    have eg : F.map f ≫ F.map j = (X ⋙ F).map (stop _) := by rw [← F.map_comp, ef]; rfl
    rcases b with _|_ <;>
      simp [Cell.comp_f, Fintype.sum_sum_type, toPair_inr, toPair_inl _ _ _ _ _ ef,
        toPair_inl (X ⋙ F) (F.map j) _ a (F.map f) eg]

end Cube
end OAI.NumberTheory.Transcendence
