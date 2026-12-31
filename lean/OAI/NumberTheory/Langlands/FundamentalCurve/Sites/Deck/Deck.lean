module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian

/-!
# Discrete group quotients of Displays

`Deck D G` presents the action of a discrete group G on a Display D by giving the action
quotient and its grading directly. It has the same objects, every arrow has a tag in G,
the arrows with tag 1 are precisely those from D, and there are canonical isomorphisms
`shift g X` with tag g from X to its move by g. This covers weak actions on presentation
sites (FC:rec) and strict actions on slices (FC:over). The tag in this presentation is
an *element* of G (not locally varying); as usual the topology takes care of gluing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k}

/-- Deck data. Left action conventions (`tag (f ≫ g) = tag g * tag f`). -/
structure Deck (D : Display k) (G : Type) [Group G] where
  /-- Arrows in the quotient -/
  Arr : D.Test → D.Test → Type 1
  unit {X Y : D.Test} : (X ⟶ Y) → Arr X Y
  comp {X Y Z} : Arr X Y → Arr Y Z → Arr X Z
  id_comp {X Y} (f : Arr X Y) : comp (unit (𝟙 X)) f = f
  comp_id {X Y} (f : Arr X Y) : comp f (unit (𝟙 Y)) = f
  assoc {X Y Z W} (f : Arr X Y) (g : Arr Y Z) (h : Arr Z W) :
    comp (comp f g) h = comp f (comp g h)
  unit_comp {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) :
    unit (f ≫ g) = comp (unit f) (unit g)
  proj {X Y} : Arr X Y → (X.base ⟶ Y.base)
  proj_unit {X Y : D.Test} (f : X ⟶ Y) : proj (unit f) = baseMap f
  proj_comp {X Y Z} (f : Arr X Y) (g : Arr Y Z) :
    proj (comp f g) = proj f ≫ proj g
  tag' {X Y} : Arr X Y → G
  tag_unit' {X Y : D.Test} (f : X ⟶ Y) : tag' (unit f) = 1
  tag_comp' {X Y Z} (f : Arr X Y) (g : Arr Y Z) : tag' (comp f g) = tag' g * tag' f
  injective {X Y : D.Test} : Function.Injective (@unit X Y)
  lift {X Y} (f : Arr X Y) : tag' f = 1 → ∃ g, unit g = f
  /-- Action on D -/
  move (g : G) : DisplayMap D D
  shift' (g : G) (X : D.Test) : Arr X ((move g).obj X)
  iso' (g X) : ∃ h, comp (shift' g X) h = unit (𝟙 _) ∧ comp h (shift' g X) = unit (𝟙 _)
  tag_shift' (g X) : tag' (shift' g X) = g
  proj_shift (g X) : proj (shift' g X) = 𝟙 X.base
  natural' (g) {X Y : D.Test} (f : X ⟶ Y) :
    comp (unit f) (shift' g Y) = comp (shift' g X) (unit ((move g).map f))

namespace Deck

variable {G : Type} [Group G] (S : Deck D G) {X Y : D.Test}

/-- Presentation of the action quotient. -/
def quot : Display k where
  Obj := D.Obj
  Arr x y := S.Arr ⟨_, x⟩ ⟨_, y⟩
  id _ := S.unit (𝟙 _)
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc
  proj := S.proj
  proj_id _ := (S.proj_unit _).trans (baseMap_id _)
  proj_comp := S.proj_comp

/-- Projection into the quotient. -/
def incl : DisplayMap D S.quot where
  data X := X.data
  map' := S.unit
  map_id' _ := rfl
  map_comp' := S.unit_comp
  base_map' := S.proj_unit

/-- Test viewed upstairs. -/
abbrev up (X : S.quot.Test) : D.Test := ⟨X.base, X.data⟩

@[simp] theorem up_base (X) : (S.up X).base = X.base := rfl

@[simp] theorem up_incl (X) : S.up (S.incl.obj X) = X := rfl

@[simp] theorem incl_up (X) : S.incl.obj (S.up X) = X := rfl

theorem incl_injective {X Y : D.Test} :
    Function.Injective (S.incl.map (X := X) (Y := Y)) := S.injective

/-- The group element attached to an arrow. -/
def tag {X Y : S.quot.Test} (f : X ⟶ Y) : G := S.tag' f

@[simp] theorem tag_incl (f : X ⟶ Y) : S.tag (S.incl.map f) = 1 := S.tag_unit' f

@[simp] theorem tag_id (X) : S.tag (𝟙 X) = 1 := S.tag_incl (𝟙 (S.up X))

@[simp] theorem tag_comp {X Y Z : S.quot.Test} (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.tag (f ≫ g) = S.tag g * S.tag f := S.tag_comp' _ _

@[simp] theorem tag_inv {X Y : S.quot.Test} (f : X ⟶ Y) [IsIso f] :
    S.tag (inv f) = (S.tag f)⁻¹ := by
  apply mul_left_cancel (a := S.tag f)
  rw [← S.tag_comp]
  simp

/-- Lift an arrow of tag 1. -/
def ofTag (f : S.incl.obj X ⟶ S.incl.obj Y) (h : S.tag f = 1) : X ⟶ Y :=
  (S.lift f h).choose

@[simp] theorem incl_ofTag (f : S.incl.obj X ⟶ S.incl.obj Y) (h) :
    S.incl.map (S.ofTag f h) = f := (S.lift f h).choose_spec

/-- Canonical isomorphism over g. -/
def shift (g : G) (X : D.Test) : S.incl.obj X ⟶ S.incl.obj ((S.move g).obj X) :=
  S.shift' g X

instance (g X) : IsIso (S.shift g X) := ⟨S.iso' g X⟩

@[simp] theorem tag_shift (g X) : S.tag (S.shift g X) = g := S.tag_shift' _ _

@[simp] theorem base_shift (g X) : baseMap (S.shift g X) = 𝟙 X.base :=
  S.proj_shift _ _

@[reassoc] theorem natural (g) (f : X ⟶ Y) :
    S.incl.map f ≫ S.shift g Y = S.shift g X ≫ S.incl.map ((S.move g).map f) :=
  S.natural' _ _


theorem factor (g : G) (f : S.incl.obj X ⟶ S.incl.obj Y) (hf : S.tag f = g) :
    ∃ h : (S.move g).obj X ⟶ Y, f = S.shift g X ≫ S.incl.map h := by
  exact ⟨S.ofTag (inv (S.shift g X) ≫ f) (by simp [hf]), by simp⟩

theorem cartesian_incl {f : X ⟶ Y} (hf : Cartesian f) :
    Cartesian (S.incl.map f) := by
  suffices ∀ (Z : D.Test) (g : S.incl.obj Z ⟶ S.incl.obj Y) (p : Z.base ⟶ X.base),
      baseMap g = p ≫ baseMap f →
      ∃! l, l ≫ S.incl.map f = g ∧ baseMap l = p by
    intro Z g p e
    rw [S.incl.base_map] at e
    exact this (S.up Z) g p e
  intro Z g p
  generalize hg : S.tag g = t
  obtain ⟨g, rfl⟩ := S.factor t g hg
  intro e
  rw [baseMap_comp, S.base_shift, S.incl.base_map, Category.id_comp] at e
  obtain ⟨l, el, ep⟩ := hf.exists_lift g p e
  refine ⟨S.shift t Z ≫ S.incl.map l, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← S.incl.map_comp, el]
  · simp [ep]
  · rintro l' ⟨e₁, e₂⟩
    have ht : S.tag l' = t := by simpa using congrArg S.tag e₁
    obtain ⟨l', rfl⟩ := S.factor t l' ht

    rw [Category.assoc, cancel_epi, ← S.incl.map_comp] at e₁
    rw [baseMap_comp, S.base_shift, S.incl.base_map, Category.id_comp] at e₂
    rw [hf.ext (e₂.trans ep.symm) ((S.incl_injective e₁).trans el.symm)]

theorem cartesian_of_incl {f : X ⟶ Y} (hf : Cartesian (S.incl.map f)) :
    Cartesian f := by
  intro Z g p e
  obtain ⟨l, el, ep⟩ := hf.exists_lift (S.incl.map g) p (by simpa)
  have ht : S.tag l = 1 := by simpa using congrArg S.tag el
  obtain ⟨l, rfl⟩ : ∃ l', S.incl.map l' = l := ⟨_, S.incl_ofTag l ht⟩
  refine ⟨l, ⟨S.incl_injective (by simpa), by simpa using ep⟩, ?_⟩
  rintro l' ⟨e₁, e₂⟩
  apply S.incl_injective
  apply hf.ext (by rw [ep, S.incl.base_map, e₂])
  rw [el, ← S.incl.map_comp, e₁]

theorem cartesian_move (g) {f : X ⟶ Y} (hf : Cartesian f) :
    Cartesian ((S.move g).map f) := by
  apply S.cartesian_of_incl
  rw [← IsIso.inv_hom_id_assoc (S.shift g X) (S.incl.map ((S.move g).map f)), ← S.natural]
  exact (Cartesian.of_iso _).comp ((S.cartesian_incl hf).comp (Cartesian.of_iso _))


instance : IsSiteMap S.incl := ⟨fun _ => S.cartesian_incl⟩
instance (g) : IsSiteMap (S.move g) := ⟨fun _ => S.cartesian_move g⟩

theorem hasLift {Y : S.quot.Test} {R : Aff k} {p : R ⟶ Y.base} (h : HasLift (S.up Y) p) :
    HasLift Y p := by
  obtain ⟨x, f, hf, hp⟩ := h
  exact ⟨x, S.incl.map f, S.cartesian_incl hf, (S.incl.base_map _).trans hp⟩

instance [IsSite D] : IsSite S.quot where
  hasLift _ _ _ h := S.hasLift (IsSite.hasLift _ _ h)

instance [IsPrest D] : IsPrest S.quot where
  cartesian {X Y} f := by
    obtain ⟨g, e⟩ := S.factor (X := S.up X) (Y := S.up Y) (S.tag f) f rfl
    rw [e]
    change Cartesian (S.shift (S.tag f) (S.up X) ≫ S.incl.map g)
    exact (Cartesian.of_iso _).comp (S.cartesian_incl (IsPrest.cartesian g))
  hasLift _ _ _ := S.hasLift (IsPrest.hasLift _ _)

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
