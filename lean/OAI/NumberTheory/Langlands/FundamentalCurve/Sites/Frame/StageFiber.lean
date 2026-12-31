module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


namespace Frame

open Context
variable {k Z : Type} [CommRing k] [Group Z]
variable (F : Frame k Z) {sep : Bool} {c : Context Z}
variable {A B C : (F.P.obj c).Test}

/-- The point of a stage with identity label. -/
abbrev home (sep : Bool) (A : (F.P.obj c).Test) (ha : F.good A) :
    (F.stage sep c).Test :=
  F.point sep (F.test A ha) (𝟙 c)

@[simp] theorem label_home (sep : Bool) (ha : F.good A) :
    F.label (F.home sep A ha) = 𝟙 c := rfl

@[simp] theorem under_home (sep : Bool) (ha : F.good A) :
    F.under (F.home sep A ha) = F.test A ha := rfl

/-- Home functor on arrows. -/
def homeMap {ha : F.good A} {hb : F.good B} (a : A ⟶ B) :
    F.home sep A ha ⟶ F.home sep B hb :=
  F.stageArr (F.fiberMap a) (by
    rw [F.subst_fiberMap, label_home, Category.comp_id]
    apply F.agree_refl)

@[simp] theorem forget_homeMap (ha hb) (a : A ⟶ B) :
    F.forget (F.homeMap a : F.home sep A ha ⟶ F.home sep B hb) =
      F.fiberMap a := rfl

@[simp] theorem baseMap_homeMap (ha hb) (a : A ⟶ B) :
    baseMap (F.homeMap a : F.home sep A ha ⟶ F.home sep B hb) = baseMap a :=
  F.baseMap_fiberMap ha hb a

@[simp] theorem homeMap_id (ha) :
    F.homeMap (𝟙 A) = 𝟙 (F.home sep A ha) :=
  F.stage_ext (F.fiberMap_id ha)

theorem homeMap_comp (ha hb hc) (a : A ⟶ B) (b : B ⟶ C) :
    (F.homeMap (a ≫ b) : F.home sep A ha ⟶ F.home sep C hc) =
      (F.homeMap a : _ ⟶ F.home sep B hb) ≫ F.homeMap b :=
  F.stage_ext (F.fiberMap_comp ha hb hc a b)

theorem cartesian_fiberMap (ha hb) {a : A ⟶ B} (h : Cartesian a) :
    Cartesian (F.fiberMap a : F.test A ha ⟶ F.test B hb) :=
  F.cartesian_of_total ((Pseudo.cartesian_incl_map_iff a).mpr h)

theorem cartesian_homeMap (ha hb) {a : A ⟶ B} (h : Cartesian a) :
    Cartesian (F.homeMap a : F.home sep A ha ⟶ F.home sep B hb) :=
  ((F.space _ _).cartesian_iff _).mpr (F.cartesian_fiberMap ha hb h)

/-- Substitution label of the underlying map. -/
abbrev stepOf {X Y : (F.stage sep c).Test} (f : X ⟶ Y) := F.subst (F.forget f)

@[simp] theorem stepOf_comp {X Y W : (F.stage sep c).Test} (f : X ⟶ Y) (g : Y ⟶ W) :
    F.stepOf (f ≫ g) = F.stepOf f ≫ F.stepOf g := rfl

section
variable {X : (F.stage sep c).Test} {s : F.idx (F.under X) ⟶ c}

theorem agree_home {ha} (f : X ⟶ F.home sep A ha) :
    F.Agree sep (F.under X) (F.label X) (F.stepOf f) := by
  simpa only [label_home, Category.comp_id] using F.agrees f

variable (hs : F.Agree sep (F.under X) (F.label X) s)

/-- Constructor into home position with specified label. -/
def toHome {ha : F.good A} (hs : F.Agree sep (F.under X) (F.label X) s)
    (a : F.evalObj (F.under X) s ⟶ A) : X ⟶ F.home sep A ha :=
  F.stageArr (F.arr s a) (by
    rw [F.subst_arr, label_home, Category.comp_id]
    exact hs)

@[simp] theorem forget_toHome (ha a) :
    F.forget (F.toHome hs a : X ⟶ F.home sep A ha) = F.arr s a := rfl

@[simp] theorem stepOf_toHome (ha a) :
    F.stepOf (F.toHome hs a : X ⟶ F.home sep A ha) = s := rfl

theorem exists_toHome {ha} (f : X ⟶ F.home sep A ha) (h : F.stepOf f = s) :
    ∃ a, f = F.toHome hs a := by
  obtain ⟨a, e⟩ := F.exists_arr _ h
  exact ⟨a, F.stage_ext e⟩

theorem toHome_injective (ha : F.good A) :
    Function.Injective (F.toHome (ha := ha) hs) :=
  fun _ _ h => (F.arr_inj (Y := F.test A ha)).mp (congrArg F.forget h)

theorem toHome_comp_homeMap (ha hb) (a : F.evalObj (F.under X) s ⟶ A) (b : A ⟶ B) :
    F.toHome hs a ≫ (F.homeMap b : F.home sep A ha ⟶ F.home sep B hb) =
      F.toHome hs (a ≫ b) :=
  F.stage_ext (F.arr_comp_fiberMap ha hb a b)

end

variable {X Y : (F.stage false c).Test}

theorem stepOf_home {ha} (f : X ⟶ F.home false A ha) : F.stepOf f = F.label X :=
  (F.agree_false.mp (F.agree_home f)).symm

/-- On the unseparated stage. -/
def arrive {ha : F.good A} (a : (F.eval c).obj X ⟶ A) : X ⟶ F.home false A ha :=
  F.toHome (F.agree_refl _ _) a

@[simp] theorem forget_arrive (ha a) :
    F.forget (F.arrive a : X ⟶ F.home false A ha) = F.arr (F.label X) a := rfl

theorem arrive_injective (ha : F.good A) : Function.Injective (F.arrive (X := X) (ha := ha)) :=
  F.toHome_injective (F.agree_refl _ _) ha

theorem arrive_comp_homeMap (ha hb) (a : (F.eval c).obj X ⟶ A) (b : A ⟶ B) :
    F.arrive a ≫ (F.homeMap b : F.home false A ha ⟶ F.home false B hb) =
      F.arrive (a ≫ b) :=
  F.toHome_comp_homeMap (F.agree_refl _ _) ha hb a b

theorem comp_arrive (ha : F.good A) (f : X ⟶ Y) (a : (F.eval c).obj Y ⟶ A) :
    f ≫ (F.arrive a : Y ⟶ F.home false A ha) =
      F.arrive ((F.eval c).map f ≫ a) :=
  F.stage_ext (F.comp_arr (W := F.test A ha) (F.forget f) (F.agrees_false f) a)

/-- The counit of (partial) adjunction. -/
def evalHome {A : (F.P.obj c).Test} (ha : F.good A) :
    (F.eval c).obj (F.home false A ha) ⟶ A :=
  F.P.unit A

instance (ha : F.good A) : IsIso (F.evalHome ha) := F.P.unit_iso A

theorem arrive_evalHome (ha : F.good A) :
    F.arrive (F.evalHome ha) = 𝟙 (F.home false A ha) := F.stage_ext (by rfl)

theorem arrive_eval {ha} (f : X ⟶ F.home false A ha) :
    F.arrive ((F.eval c).map f ≫ F.evalHome ha) = f := by
  rw [← F.comp_arrive, F.arrive_evalHome, Category.comp_id]

theorem evalHome_nat (ha hb) (a : A ⟶ B) :
    (F.eval c).map (F.homeMap a) ≫ F.evalHome hb = F.evalHome ha ≫ a := by
  apply F.arrive_injective hb
  rw [F.arrive_eval, ← F.arrive_comp_homeMap ha, F.arrive_evalHome, Category.id_comp]

theorem eval_arrive (ha : F.good A) (a : (F.eval c).obj X ⟶ A) :
    (F.eval c).map (F.arrive a) ≫ F.evalHome ha = a :=
  F.arrive_injective ha (F.arrive_eval _)

theorem arrive_id_comp_homeMap (hb) (b : (F.eval c).obj X ⟶ B)
    (ha : F.good ((F.eval c).obj X)) :
    F.arrive (𝟙 _) ≫ (F.homeMap b : F.home false _ ha ⟶ F.home false B hb) =
      F.arrive b := by
  rw [F.arrive_comp_homeMap, Category.id_comp]

/-- No restriction on the fiber. -/
def FullAt (c : Context Z) : Prop := ∀ A : (F.P.obj c).Test, F.good A

variable (h : F.FullAt c)

/-- For a full fiber, adjoint display map to evaluation. -/
abbrev returnHome (h : F.FullAt c) : DisplayMap (F.P.obj c) (F.stage false c) where
  data A := (F.home false A (h A)).data
  map' a := F.homeMap a
  map_id' _ := F.homeMap_id _
  map_comp' a b := F.homeMap_comp _ _ _ a b
  base_map' a := F.baseMap_homeMap _ _ a

instance : IsSiteMap (F.returnHome h) where
  cartesian _ ha := F.cartesian_homeMap _ _ ha

/-- Evaluation adjunction on the nose, in case of a full fiber. -/
def evalAdj : (F.eval c).functor ⊣ (F.returnHome h).functor where
  unit :=
    { app := fun X => F.arrive (𝟙 _)
      naturality := fun X Y f => by
        refine (F.comp_arrive (h _) f (𝟙 _)).trans ?_
        rw [Category.comp_id]
        exact (F.arrive_id_comp_homeMap (h _) _ (h _)).symm }
  counit :=
    { app := fun A => F.evalHome (h A)
      naturality := fun A B a => F.evalHome_nat (h A) (h B) a }
  left_triangle_components X := F.eval_arrive (h _) (𝟙 _)
  right_triangle_components A :=
    (F.arrive_id_comp_homeMap (h A) (F.evalHome (h A)) (h _)).trans (F.arrive_evalHome (h A))

instance : IsIso (F.evalAdj h).counit := by
  have this (A : (F.P.obj c).Test) : IsIso ((F.evalAdj h).counit.app A) :=
    inferInstanceAs (IsIso (F.evalHome (h A)))
  exact NatIso.isIso_of_isIso_app _

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
