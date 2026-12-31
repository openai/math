module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Total
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


open Context

/-- Data for a curve site. The diagram over contexts should consist of prestacks; we separate
that property and stability of the restriction as `Vertical`. -/
structure Frame (k Z : Type) [CommRing k] [Group Z] where
  P : Pseudo k (Context Z)
  good {c} : (P.obj c).Test → Prop
  tube : (P.obj (free Z 2)).Eqn

variable {k Z : Type} [CommRing k] [Group Z]

namespace Frame

variable (F : Frame k Z)

/-- Conditions for a frame to define the vertical site. -/
class Vertical : Prop where
  prest (c : Context Z) : IsPrest (F.P.obj c)
  stable {c} {X Y : (F.P.obj c).Test} (f : X ⟶ Y) :
    IsFlatMap (baseMap f) → F.good Y → F.good X

attribute [instance] Vertical.prest

/-- The unrestricted frame, giving 𝓔*. -/
abbrev unrestricted : Frame k Z where
  P := F.P
  good := fun _ => True
  tube := F.tube

instance (P : Pseudo k (Context Z)) [∀ c, IsPrest (P.obj c)] (tube) :
    Vertical (Frame.mk P (fun _ => True) tube) where
  prest c := inferInstanceAs (IsPrest (P.obj c))
  stable _ _ _ := trivial

/-- Restricted tests. -/
structure Obj (S : Aff k) where
  val : F.P.TotalObj S
  ok : F.good val.fiber

/-- The frame site. -/
def site : Display k where
  Obj := F.Obj
  Arr x y := F.P.TotalArr x.val y.val
  id x := F.P.total.id x.val
  comp := F.P.total.comp
  id_comp := F.P.total.id_comp
  comp_id := F.P.total.comp_id
  assoc := F.P.total.assoc
  proj := F.P.total.proj
  proj_id x := F.P.total.proj_id x.val
  proj_comp := F.P.total.proj_comp

/-- Forgetting `ok`. -/
abbrev toTotal : DisplayMap F.site F.P.total where
  data X := X.data.val
  map' f := f
  map_id' _ := rfl
  map_comp' _ _ := rfl
  base_map' _ := rfl

/-- Index context. -/
abbrev idx (X : F.site.Test) : Context Z := X.data.val.idx

/-- Test in the fiber over the index context. -/
abbrev fiber (X : F.site.Test) : (F.P.obj (F.idx X)).Test := X.data.val.fiber

theorem ok (X : F.site.Test) : F.good (F.fiber X) := X.data.ok

variable {c d : Context Z}
variable {X Y W : F.site.Test}

/-- Index substitution. -/
abbrev subst (f : X ⟶ Y) : F.idx X ⟶ F.idx Y := f.idx

@[simp] theorem subst_id (X : F.site.Test) : F.subst (𝟙 X) = 𝟙 _ := rfl

@[simp] theorem subst_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    F.subst (f ≫ g) = F.subst f ≫ F.subst g := rfl

/-- Constructor. -/
abbrev test (A : (F.P.obj c).Test) (h : F.good A) : F.site.Test :=
  ⟨A.base, ⟨c, A.data⟩, h⟩

@[simp] theorem idx_test (A : (F.P.obj c).Test) (h) :
    F.idx (F.test A h) = c := rfl

@[simp] theorem fiber_test (A : (F.P.obj c).Test) (h) :
    F.fiber (F.test A h) = A := rfl

/-- Evaluation at a labelled test. -/
abbrev evalObj (X : F.site.Test) (s : F.idx X ⟶ c) : (F.P.obj c).Test :=
  (F.P.map s).obj (F.fiber X)

def arr (s : F.idx X ⟶ F.idx Y) (a : F.evalObj X s ⟶ F.fiber Y) : X ⟶ Y := ⟨s, a⟩

@[simp] theorem subst_arr (s a) : F.subst (F.arr s a : X ⟶ Y) = s := rfl

@[simp] theorem baseMap_arr (s a) : baseMap (F.arr s a : X ⟶ Y) = baseMap a := rfl

theorem exists_arr (f : X ⟶ Y) {s} (h : F.subst f = s) : ∃ a, f = F.arr s a := by
  subst s
  exact ⟨f.val, rfl⟩

@[simp] theorem arr_inj {s a b} : (F.arr s a : X ⟶ Y) = F.arr s b ↔ a = b :=
  Pseudo.arr_inj (X := F.toTotal.obj X) (Y := F.toTotal.obj Y)

variable {s : F.idx X ⟶ c} {t : F.idx Y ⟶ c} {u : F.idx W ⟶ c}

/-- Map on evaluations for an arrow preserving labels. -/
def evalMap (f : X ⟶ Y) (h : F.subst f ≫ t = s) :
    F.evalObj X s ⟶ F.evalObj Y t :=
  F.P.mult _ _ h _ ≫ (F.P.map t).map f.val

@[simp] theorem baseMap_evalMap (f : X ⟶ Y) (h : F.subst f ≫ t = s) :
    baseMap (F.evalMap f h) = baseMap f := by
  simp only [evalMap, baseMap_comp, Pseudo.mult_base, DisplayMap.base_map, Category.id_comp]
  rfl

theorem comp_arr_total (f : X ⟶ Y) (h : F.subst f ≫ t = s)
    {A : (F.P.obj c).Test} (a : F.evalObj Y t ⟶ A) :
    F.toTotal.map f ≫ (Pseudo.arr t a : _ ⟶ (F.P.incl c).obj A) =
      Pseudo.arr s (F.evalMap f h ≫ a) := by
  rw [evalMap, Category.assoc]
  exact Pseudo.comp_def _ _ h

theorem comp_arr (f : X ⟶ Y)
    {t : F.idx Y ⟶ F.idx W} {s} (h : F.subst f ≫ t = s) (a) :
    f ≫ (F.arr t a : Y ⟶ W) = F.arr s (F.evalMap f h ≫ a) :=
  F.comp_arr_total f h a

theorem evalMap_id (s : F.idx X ⟶ c) :
    F.evalMap (𝟙 X) (Category.id_comp s) = 𝟙 (F.evalObj X s) :=
  F.P.unit_left s (F.fiber X)

theorem evalMap_comp (f : X ⟶ Y) (g : Y ⟶ W)
    (h : F.subst f ≫ t = s) (h' : F.subst g ≫ u = t) :
    F.evalMap (f ≫ g) (show _ ≫ u = s by simp [h, h']) =
      F.evalMap f h ≫ F.evalMap g h' := by
  have e : F.subst (f ≫ g) ≫ u = s := by simp [h, h']
  have p := F.comp_arr_total (f ≫ g) e (𝟙 _)
  rw [DisplayMap.map_comp, Category.assoc, F.comp_arr_total g h', F.comp_arr_total f h,
    Category.comp_id, Category.comp_id] at p
  exact Pseudo.arr_inj.mp p.symm

/-- Equation data on evaluations is stable. -/
theorem evalObj_map (I : (F.P.obj c).Eqn) (f : X ⟶ Y) (h : F.subst f ≫ t = s) :
    (I.on (F.evalObj Y t)).map (coeff (baseMap f)) = I.on (F.evalObj X s) := by
  have e := I.map (F.evalMap f h)
  rw [F.baseMap_evalMap] at e
  exact e

/-- Arrow from the fiber. -/
def fiberMap {A B : (F.P.obj c).Test} {ha : F.good A} {hb : F.good B} (a : A ⟶ B) :
    F.test A ha ⟶ F.test B hb :=
  (F.P.incl c).map a

section
variable {A B C : (F.P.obj c).Test}

@[simp] theorem subst_fiberMap (ha hb) (a : A ⟶ B) :
    F.subst (F.fiberMap a : F.test A ha ⟶ F.test B hb) = 𝟙 c := rfl

@[simp] theorem baseMap_fiberMap (ha hb) (a : A ⟶ B) :
    baseMap (F.fiberMap a : F.test A ha ⟶ F.test B hb) = baseMap a :=
  (F.P.incl c).base_map a

@[simp] theorem fiberMap_id (ha) :
    F.fiberMap (𝟙 A) = 𝟙 (F.test A ha) :=
  (F.P.incl c).map_id A

theorem fiberMap_comp (ha hb hc) (a : A ⟶ B) (b : B ⟶ C) :
    (F.fiberMap (a ≫ b) : F.test A ha ⟶ F.test C hc) =
      (F.fiberMap a : _ ⟶ F.test B hb) ≫ F.fiberMap b :=
  (F.P.incl c).map_comp a b

theorem arr_comp_fiberMap (ha hb) (a : F.evalObj X s ⟶ A) (b : A ⟶ B) :
    F.arr s a ≫ (F.fiberMap b : F.test A ha ⟶ F.test B hb) = F.arr s (a ≫ b) :=
  Pseudo.arr_comp_incl (X := F.toTotal.obj X) s a b

end

theorem cartesian_of_total {f : X ⟶ Y} (h : Cartesian (F.toTotal.map f)) :
    Cartesian f :=
  fun _ g p e => h (F.toTotal.map g) p e

section
variable [F.Vertical]

theorem exists_clean_lift (Y : F.site.Test) {S} (p : S ⟶ Y.base) (hp : IsFlatMap p) :
    ∃ (x : F.site.Obj S) (f : (⟨_, x⟩ : F.site.Test) ⟶ Y),
      Cartesian (F.toTotal.map f) ∧ baseMap f = p := by
  obtain ⟨x, f, hf, e⟩ := IsPrest.hasLift (F.fiber Y) p
  have h := Vertical.stable (F := F) f (e.symm ▸ hp) (F.ok Y)
  exact ⟨(F.test _ h).data, F.fiberMap (hb := F.ok Y) f,
    (Pseudo.cartesian_incl_map_iff f).mpr hf, (F.baseMap_fiberMap _ _ f).trans e⟩

instance : IsSite F.site where
  hasLift Y _ p hp := by
    obtain ⟨x, f, hf, e⟩ := F.exists_clean_lift Y p hp
    exact ⟨x, f, F.cartesian_of_total hf, e⟩

instance : IsSiteMap F.toTotal where
  cartesian {X Y} {f} hp hf := by
    obtain ⟨x, g, h, e⟩ := F.exists_clean_lift Y (baseMap f) hp
    let i := hf.iso (F.cartesian_of_total h) (.refl _) (by simp [e])
    have : IsIso (F.toTotal.map i.hom) := F.toTotal.functor.map_isIso _
    have w := (Cartesian.of_iso (F.toTotal.map i.hom)).comp h
    rwa [← DisplayMap.map_comp, Cartesian.iso_fac] at w

end

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
