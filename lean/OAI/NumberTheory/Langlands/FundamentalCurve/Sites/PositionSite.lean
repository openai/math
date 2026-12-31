module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-!
# Positioning across an isomorphism of fields: reindexing displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [CommRing k] [CommRing l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


abbrev al (R : CommAlgCat.{0} k) : CommAlgCat.{0} l := (e.obj (Opposite.op R)).unop

theorem al_bijective : Function.Bijective e.al :=
  ⟨fun _ _ h => congrArg Opposite.unop (e.obj_bijective.injective (congrArg Opposite.op h)),
   fun R => (e.obj_bijective.surjective (Opposite.op R)).imp' Opposite.unop fun _ => congrArg Opposite.unop⟩

theorem al_scalars (R : CommAlgCat.{0} k) (x : k) :
    algebraMap l (e.al R) (e.equiv x) = algebraMap k R x := e.algebraMap_eq (Opposite.op R) x

abbrev via (f : R ⟶ S) : e.al R ⟶ e.al S := (e.map f.op).unop
abbrev rev (f : e.al R ⟶ e.al S) : R ⟶ S := (e.pull f.op).unop

theorem via_id (R) : e.via (𝟙 R) = 𝟙 _ := rfl
theorem via_comp (f : R ⟶ S) (g : S ⟶ T) :
    e.via (f ≫ g) = e.via f ≫ e.via g := rfl
theorem rev_via (f : R ⟶ S) : e.rev (e.via f) = f := rfl
theorem via_rev (f : e.al R ⟶ e.al S) : e.via (e.rev f) = f := rfl

theorem via_bijective : Function.Bijective (e.via (R := R) (S := S)) :=
  ⟨fun _ _ h => congrArg e.rev h, fun f => ⟨e.rev f, rfl⟩⟩


end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k l : Type} [CommRing k] [CommRing l]

namespace View

variable {e : Retag k l} {D : Display k} {E : Display l} (F : View e D E)

structure Reindex : Prop where
  obj : Function.Bijective F.obj
  map {X Y : D.Test} : Function.Bijective (F.map (X := X) (Y := Y))

namespace Reindex

variable {F} (h : F.Reindex)
include h

variable {X Y : D.Test}

theorem cartesian_iff (f : X ⟶ Y) : Cartesian (F.map f) ↔ Cartesian f := by
  constructor
  · intro c Z g p eq
    obtain ⟨a,⟨u,v⟩,uniq⟩ := c (F.map g) (e.map p) (by rw [F.base_map,F.base_map, eq]; rfl)
    obtain ⟨b,rfl⟩ := h.map.surjective a
    refine ⟨b, ⟨h.map.injective (by rwa [F.map_comp]), e.map_bijective.injective ?_⟩,
      fun j ⟨s,t⟩ => h.map.injective (uniq _ ⟨by rw [← F.map_comp, s], by rw [F.base_map, t]⟩)⟩
    rwa [← F.base_map]
  · intro c Z'
    obtain ⟨Z,rfl⟩ := h.obj.surjective Z'
    intro g' p' eq
    obtain ⟨g,rfl⟩ := h.map.surjective g'
    obtain ⟨p,rfl⟩ := e.map_bijective.surjective p'

    rw [F.base_map, F.base_map] at eq
    obtain ⟨a,⟨u,v⟩,uniq⟩ := c g p (e.map_bijective.injective eq)
    refine ⟨F.map a, ⟨by rw [← F.map_comp, u], by rw [F.base_map, v]⟩, ?_⟩
    rintro j ⟨s,t⟩
    obtain ⟨b,rfl⟩ := h.map.surjective j
    rw [F.base_map] at t
    exact congrArg F.map (uniq _ ⟨h.map.injective (by rwa [F.map_comp]), e.map_bijective.injective t⟩)

theorem dense : IsDenseView F where
  vflat g := ⟨(h.cartesian_iff _).mpr g.cartesian, by rw [F.base_map]; exact g.flat⟩
  cover Y := by
    obtain ⟨X,rfl⟩ := h.obj.surjective Y
    exact .all fun _ f => ⟨X, f, 𝟙 _, Category.comp_id _⟩
  full f := .all fun _ g => h.map.surjective (F.map g ≫ f)
  faithful _ _ hh := .all fun _ _ => by rw [h.map.injective hh]

theorem locally [IsSite D] [IsSite E] (X : D.Test) (Q : ∀ ⦃Y⦄, (Y ⟶ F.obj X) → Prop) :
    Locally X (fun _ f => Q (F.map f)) ↔ Locally (F.obj X) Q := by
  refine ⟨fun H => ?_, F.comapLocally⟩
  have := h.dense
  refine Locally.of_sieve (F.push_mem H) ?_
  rintro Y _ ⟨Z,f,g,hf,rfl⟩
  obtain ⟨W,rfl⟩ := h.obj.surjective Y
  obtain ⟨j,rfl⟩ := h.map.surjective g
  exact F.map_comp j f ▸ hf j

theorem equivalence : F.functor.IsEquivalence where
  faithful := ⟨fun h' => h.map.injective h'⟩
  full := ⟨h.map.surjective⟩
  essSurj := ⟨by intro Y; obtain ⟨X,rfl⟩ := h.obj.surjective Y; exact ⟨X, ⟨Iso.refl _⟩⟩⟩

theorem sections_bijective (P : E.Testᵒᵖ ⥤ Type*) :
    Function.Bijective (F.functor.op.sectionsPrecomp (P := P)) :=
  letI := h.equivalence
  F.functor.op.bijective_sectionsPrecomp _

end Reindex
end View

namespace Retag

variable (e : Retag k l) (D : Display l)

/-- Positioning a display over a desired ring via relabel. -/
def site : Display k where
  Obj S := D.Obj (e.obj S)
  Arr := D.Arr
  id := D.id
  comp := D.comp
  id_comp := D.id_comp
  comp_id := D.comp_id
  assoc := D.assoc
  proj f := e.pull (D.proj f)
  proj_id X := congrArg e.pull (D.proj_id X)
  proj_comp f g := congrArg e.pull (D.proj_comp f g)

def visit : View e (e.site D) D where
  data X := X.data
  map' f := f
  id' _ := rfl
  comp' _ _ := rfl
  base' _ := rfl

theorem visit_reindex : (e.visit D).Reindex where
  obj := by
    constructor
    · rintro ⟨S,x⟩ ⟨T,y⟩ h
      cases e.obj_bijective.injective (congrArg Display.Test.base h)
      cases h
      rfl
    · rintro ⟨S,x⟩
      obtain ⟨T,rfl⟩ := e.obj_bijective.surjective S
      exact ⟨⟨T,x⟩,rfl⟩
  map := Function.bijective_id

instance : IsDenseView (e.visit D) := (e.visit_reindex D).dense

variable {D} {E : Display l}

theorem visit_hasLift {Y : (e.site D).Test} {S : Aff k} {p : S ⟶ Y.base}
    (h : HasLift ((e.visit D).obj Y) (e.map p)) : HasLift Y p := by
  obtain ⟨x,f,c,eq⟩ := h
  exact ⟨x,f,((e.visit_reindex D).cartesian_iff _).mp c, congrArg e.pull eq⟩

instance [IsSite D] : IsSite (e.site D) where
  hasLift _ _ _ h := e.visit_hasLift (IsSite.hasLift _ _ h)

instance [IsPrest D] : IsPrest (e.site D) where
  cartesian := fun f => ((e.visit_reindex D).cartesian_iff f).mp (IsPrest.cartesian _)
  hasLift _ _ _ := e.visit_hasLift (IsPrest.hasLift _ _)

def siteMap (F : DisplayMap D E) : DisplayMap (e.site D) (e.site E) where
  data X := F.data ((e.visit D).obj X)
  map' f := F.map ((e.visit D).map f)
  map_id' _ := F.map_id _
  map_comp' f g := F.map_comp ((e.visit D).map f) ((e.visit D).map g)
  base_map' f := congrArg e.pull (F.base_map ((e.visit D).map f))

instance (F : DisplayMap D E) [IsSiteMap F] : IsSiteMap (e.siteMap F) where
  cartesian hf c :=
    ((e.visit_reindex E).cartesian_iff _).mp
      (IsSiteMap.cartesian (F := F) hf (((e.visit_reindex D).cartesian_iff _).mpr c))

end Retag


namespace View

variable {e : Retag k l} {D : Display k} {E : Display l}
  (F : View e D E)

/-- A view as an ordinary display map into the positioned display. -/
def position : DisplayMap D (e.site E) where
  data := F.data
  map' := F.map
  map_id' := F.map_id
  map_comp' := F.map_comp
  base_map' f := congrArg e.pull (F.base_map f)

instance [IsSiteView F] : IsSiteMap F.position where
  cartesian h c :=
    ((e.visit_reindex E).cartesian_iff _).mp (IsSiteView.vflat (F := F) ⟨c,h⟩).cartesian

instance densePosition [IsSite E] [IsDenseView F] : IsDense F.position where
  cover Y := (e.visit E).comapLocally (F.hit ((e.visit E).obj Y))
  full := IsDenseView.full (F := F)
  faithful := IsDenseView.faithful (F := F)

end View

instance (e : Retag k l) {D E : Display l} [IsSite D] [IsSite E]
    (F : DisplayMap D E) [IsDense F] : IsDense (e.siteMap F) :=
  inferInstanceAs <| IsDense ((e.visit D).comp F.view).position

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
