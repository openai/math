module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

/-!
# Grothendieck construction for diagrams of displays

We keep the indexing category small (`Type`). Examples: contexts; the
one-object category of a group, giving an action quotient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

open CategoryTheory
attribute [reassoc] unit_nat mult_nat unit_left unit_right assoc

variable {k : Type} [CommRing k] {C : Type} [SmallCategory C]
variable (P : Pseudo k C) {S T U V : Aff k}

/-- Total objects. -/
structure TotalObj (S : Aff k) where
  idx : C
  val : (P.obj idx).Obj S

/-- Underlying test in the fiber. -/
abbrev TotalObj.fiber {P : Pseudo k C} (x : TotalObj P S) : (P.obj x.idx).Test := ⟨S, x.val⟩

/-- Total arrows. -/
structure TotalArr (x : TotalObj P S) (y : TotalObj P T) where
  idx : x.idx ⟶ y.idx
  val : (P.map idx).obj x.fiber ⟶ y.fiber

variable {P} {x : TotalObj P S} {y : TotalObj P T} {z : TotalObj P U} {w : TotalObj P V}

namespace TotalArr

abbrev id (x : TotalObj P S) : TotalArr P x x := ⟨_, P.unit x.fiber⟩

abbrev comp (a : TotalArr P x y) (b : TotalArr P y z) : TotalArr P x z :=
  ⟨_, P.mult a.idx b.idx rfl _ ≫ (P.map b.idx).map a.val ≫ b.val⟩

theorem comp_eq (a : TotalArr P x y) (b : TotalArr P y z) {i} (h : a.idx ≫ b.idx = i) :
    comp a b = ⟨i, P.mult _ _ h _ ≫ (P.map _).map a.val ≫ b.val⟩ := by subst i; rfl

theorem id_comp (a : TotalArr P x y) : comp (id x) a = a := by
  rw [comp_eq _ _ (Category.id_comp _)]
  simp [id, unit_left_assoc]

theorem comp_id (a : TotalArr P x y) : comp a (id y) = a := by
  rw [comp_eq _ _ (Category.comp_id _)]
  simp [id, unit_nat, unit_right_assoc]

theorem assoc (a : TotalArr P x y) (b : TotalArr P y z) (c : TotalArr P z w) :
    comp (comp a b) c = comp a (comp b c) := by
  rw [comp_eq _ _ (Category.assoc a.idx b.idx c.idx)]
  simp only [comp, DisplayMap.map_comp, Category.assoc]
  congr 1
  rw [P.assoc_assoc a.idx b.idx c.idx rfl rfl (Category.assoc _ _ _) rfl, ← P.mult_nat_assoc]

end TotalArr

variable (P)

/-- The Grothendieck construction. -/
abbrev total : Display k where
  Obj := P.TotalObj
  Arr := P.TotalArr
  id := TotalArr.id
  comp := TotalArr.comp
  id_comp := TotalArr.id_comp
  comp_id := TotalArr.comp_id
  assoc := TotalArr.assoc
  proj f := baseMap f.val
  proj_id x := P.unit_base x.fiber
  proj_comp := by intros; simp [TotalArr.comp]

variable {P} {i j l : C} {X Y Z : P.total.Test}

/-- Test constructor over fiber. -/
abbrev objMk (P : Pseudo k C) (i : C) (A : (P.obj i).Test) : P.total.Test :=
  ⟨A.base, i, A.data⟩

/-- Total arrow constructor. -/
def arr (f : X.data.idx ⟶ Y.data.idx) (a : (P.map f).obj X.data.fiber ⟶ Y.data.fiber) :
    X ⟶ Y := ⟨f, a⟩

@[simp] theorem arr_idx (f a) : (arr f a : X ⟶ Y).idx = f := rfl
@[simp] theorem arr_val (f a) : (arr f a : X ⟶ Y).val = a := rfl

theorem arr_eta (a : X ⟶ Y) : arr a.idx a.val = a := rfl

@[simp] theorem arr_inj {f a b} : (arr f a : X ⟶ Y) = arr f b ↔ a = b := by
  constructor
  · intro h
    exact eq_of_heq (TotalArr.mk.inj h).2
  · exact congrArg _

theorem exists_arr (a : X ⟶ Y) {f} (h : a.idx = f) : ∃ b, a = arr f b := by
  subst f; exact ⟨_, arr_eta a |>.symm⟩

@[simp] theorem arr_base (f a) : baseMap (arr f a : X ⟶ Y) = baseMap a := rfl
@[simp] theorem id_idx (X : P.total.Test) : (𝟙 X : X ⟶ X).idx = 𝟙 _ := rfl
@[simp] theorem comp_idx (a : X ⟶ Y) (b : Y ⟶ Z) : (a ≫ b).idx = a.idx ≫ b.idx := rfl

theorem id_def (X : P.total.Test) :
    𝟙 X = arr _ (P.unit X.data.fiber) := rfl

theorem comp_def (a : X ⟶ Y) (b : Y ⟶ Z) {f} (h : a.idx ≫ b.idx = f) :
    a ≫ b = arr f (P.mult _ _ h _ ≫ (P.map _).map a.val ≫ b.val) := TotalArr.comp_eq a b h

theorem arr_comp_arr (f a g b) {l} (h : f ≫ g = l) :
    (arr f a : X ⟶ Y) ≫ (arr g b : Y ⟶ Z) =
      arr l (P.mult _ _ h _ ≫ (P.map _).map a ≫ b) := comp_def _ _ h

/-- Fiber inclusion. -/
abbrev incl (P : Pseudo k C) (i : C) : DisplayMap (P.obj i) P.total where
  data A := (P.objMk i A).data
  map' a := arr _ (P.unit _ ≫ a)
  map_id' A := by rw [Category.comp_id]; rfl
  map_comp' a b := by
    rw [arr_comp_arr (l := 𝟙 i)]
    · rw [DisplayMap.map_comp, Category.assoc, unit_left_assoc, unit_nat_assoc]
    · exact Category.id_comp _
  base_map' a := by simp

variable {A A' : (P.obj i).Test}

@[simp]
theorem incl_map_idx (a : A ⟶ A') :
    ((P.incl i).map a).idx = 𝟙 i := rfl

theorem incl_map_def (a : A ⟶ A') :
    (P.incl i).map a = arr (𝟙 i) (P.unit _ ≫ a) := rfl

@[simp] theorem incl_map_inj (a b : A ⟶ A') :
    (P.incl i).map a = (P.incl i).map b ↔ a = b := by
  rw [incl_map_def, incl_map_def, arr_inj, cancel_epi]

theorem exists_incl_map (a : (P.incl i).obj A ⟶ (P.incl i).obj A') (h : a.idx = 𝟙 i) :
    ∃ b, a = (P.incl i).map b := by
  obtain ⟨b, rfl⟩ := exists_arr a h
  exact ⟨inv (P.unit A) ≫ b, by rw [incl_map_def, IsIso.hom_inv_id_assoc]⟩

theorem arr_comp_incl (f : X.data.idx ⟶ i) (a : (P.map f).obj X.data.fiber ⟶ A) (b : A ⟶ A') :
    (arr f a : X ⟶ (P.incl i).obj A) ≫ (P.incl i).map b = arr f (a ≫ b) := by
  rw [incl_map_def, arr_comp_arr (l := f), unit_nat_assoc, unit_right_assoc]
  exact Category.comp_id _

theorem incl_comp_arr (a : A ⟶ A') (f : i ⟶ X.data.idx) (b) :
    (P.incl i).map a ≫ (arr f b : _ ⟶ X) = arr f ((P.map f).map a ≫ b) := by
  rw [incl_map_def, arr_comp_arr (l := f), DisplayMap.map_comp, Category.assoc, unit_left_assoc]
  exact Category.id_comp _

theorem cartesian_incl_map_iff (a : A ⟶ A') :
    Cartesian ((P.incl i).map a) ↔ Cartesian a := by
  constructor
  · intro ha B b p hb
    obtain ⟨g, ⟨hg, hg'⟩, u⟩ := ha ((P.incl i).map b) p (by simpa using hb)
    have gi := congrArg TotalArr.idx hg
    simp only [comp_idx, incl_map_idx, Category.comp_id] at gi
    obtain ⟨f, rfl⟩ := exists_incl_map g gi
    refine ⟨f, ⟨?_, by simpa using hg'⟩, ?_⟩
    · rw [← DisplayMap.map_comp, incl_map_inj] at hg
      exact hg
    · rintro e ⟨he, he'⟩
      rw [← incl_map_inj]
      exact u _ ⟨by rw [← DisplayMap.map_comp, he], by simpa⟩
  · intro ha Y b p hb
    obtain ⟨f, g, rfl⟩ : ∃ f g, b = arr f g := ⟨_, _, rfl⟩
    obtain ⟨h, ⟨hh, hh'⟩, u⟩ := ha g p (by simpa using hb)
    refine ⟨arr f h, ⟨by rw [arr_comp_incl, hh], by simpa⟩, ?_⟩
    rintro e ⟨he, he'⟩
    have ei := congrArg TotalArr.idx he
    simp only [comp_idx, incl_map_idx, Category.comp_id, arr_idx] at ei
    obtain ⟨h', rfl⟩ := exists_arr e ei
    rw [arr_comp_incl, arr_inj] at he
    exact congrArg _ (u h' ⟨he, he'⟩)

instance (P : Pseudo k C) (i : C) : IsSiteMap (P.incl i) where
  cartesian _ h := (cartesian_incl_map_iff _).2 h

lemma hasLift_objMk {S} {p : S ⟶ A.base} (h : HasLift A p) :
    HasLift ((P.incl i).obj A) p := by
  obtain ⟨B, f, hf, hf'⟩ := h
  exact ⟨_, (P.incl i).map f, (cartesian_incl_map_iff _).2 hf, by simpa⟩

instance (P : Pseudo k C) [∀ i, IsSite (P.obj i)] : IsSite P.total where
  hasLift Y _ p hp := hasLift_objMk (IsSite.hasLift Y.data.fiber p hp)

/-- Canonical change-of-index arrow. -/
def shift (P : Pseudo k C) (f : i ⟶ j) (A : (P.obj i).Test) :
    (P.incl i).obj A ⟶ (P.incl j).obj ((P.map f).obj A) := arr f (𝟙 _)

variable (P)

@[simp] theorem shift_base (f : i ⟶ j) (A : (P.obj i).Test) :
    baseMap (P.shift f A) = 𝟙 A.base := by simp [shift]

@[simp] theorem shift_idx (f : i ⟶ j) (A : (P.obj i).Test) :
    (P.shift f A).idx = f := rfl

variable {P}

theorem shift_eq (a : X ⟶ Y) :
    P.shift a.idx X.data.fiber ≫ (P.incl _).map a.val = a := by
  rw [shift, arr_comp_incl, Category.id_comp]
  exact arr_eta a

@[reassoc]
theorem shift_nat (f : i ⟶ j) (a : A ⟶ A') :
    (P.incl i).map a ≫ P.shift f A' =
      P.shift f A ≫ (P.incl j).map ((P.map f).map a) := by
  simp [shift, arr_comp_incl, incl_comp_arr]

variable (P)

@[reassoc]
theorem shift_unit (A : (P.obj i).Test) :
    P.shift (𝟙 i) A ≫ (P.incl i).map (P.unit A) = 𝟙 _ := by
  rw [shift, arr_comp_incl, Category.id_comp]
  rfl

@[reassoc]
theorem shift_comp_shift (f : i ⟶ j) (g : j ⟶ l) {h} (e : f ≫ g = h)
    (A : (P.obj i).Test) :
    P.shift f A ≫ P.shift g ((P.map f).obj A) =
      P.shift h A ≫ (P.incl l).map (P.mult f g e A) := by
  rw [shift, shift, shift, arr_comp_incl, Category.id_comp, arr_comp_arr (l := h)]
  · simp
  · exact e

private theorem shift_left_inverse (f : i ⟶ j) (g : j ⟶ i) (e : f ≫ g = 𝟙 _)
    (A : (P.obj i).Test) :
    P.shift f A ≫ P.shift g ((P.map f).obj A) ≫
      (P.incl i).map (inv (P.mult f g e A) ≫ P.unit A) = 𝟙 _ := by
  rw [shift_comp_shift_assoc _ _ _ e, ← DisplayMap.map_comp,
    IsIso.hom_inv_id_assoc, shift_unit]

local instance mono_shift (f : i ⟶ j) [IsIso f] (A : (P.obj i).Test) :
    Mono (P.shift f A) where
  right_cancellation {_} a b h := by
    have e := P.shift_left_inverse f (inv f) (IsIso.hom_inv_id _) A
    rw [← Category.comp_id a, ← Category.comp_id b, ← e, ← Category.assoc,
      ← Category.assoc b, h]

instance (f : i ⟶ j) [IsIso f] (A : (P.obj i).Test) : IsIso (P.shift f A) := by
  let a := inv (P.mult f (inv f) (IsIso.hom_inv_id _) A) ≫ P.unit A
  have : IsIso ((P.incl i).map a) := by
    change IsIso ((P.incl i).functor.map a)
    infer_instance
  let b := P.shift (inv f) ((P.map f).obj A) ≫ (P.incl i).map a
  have h : P.shift f A ≫ b = 𝟙 _ := P.shift_left_inverse f _ _ A
  exact ⟨⟨b, h, by rw [← cancel_mono b, Category.assoc, h, Category.comp_id, Category.id_comp]⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo
