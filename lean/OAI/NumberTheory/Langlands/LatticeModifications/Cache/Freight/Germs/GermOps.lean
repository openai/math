module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs

/-! Inverses and functors on the germ category. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs

open CategoryTheory Filter

variable {T : Type} {l : Filter T} {C : Type*} [Category* C]
variable {x y z : Germs l C}

theorem rep_hom_inv_id (i : x ≅ y) :
    ∀ᶠ t in l, rep i.hom t ≫ rep i.inv t = 𝟙 _ := by
  rw [← eq, ← comp, of_rep, of_rep, ← id, Iso.hom_inv_id]

theorem rep_inv_hom_id (i : x ≅ y) :
    ∀ᶠ t in l, rep i.inv t ≫ rep i.hom t = 𝟙 _ :=
  rep_hom_inv_id i.symm

theorem rep_iso (i : x ≅ y) : ∀ᶠ t in l, IsIso (rep i.hom t) :=
  ((rep_hom_inv_id i).and (rep_inv_hom_id i)).mono fun _ h => ⟨_, h⟩

theorem rep_isIso (f : x ⟶ y) [IsIso f] : ∀ᶠ t in l, IsIso (rep f t) :=
  rep_iso (asIso f)

open Limits

theorem isIso [HasZeroMorphisms C] (f : Family x y) :
    IsIso (of f) ↔ ∀ᶠ t in l, IsIso (f t) := by
  classical
  constructor
  · intro _
    filter_upwards [rep_of f, rep_isIso (of f)] with t e h
    rwa [← e]
  · intro h
    refine ⟨of (fun t => if _ : IsIso (f t) then inv (f t) else 0), ?_, ?_⟩
    all_goals rw [comp, id, eq]
    all_goals exact h.mono fun t k => by simp [k]

variable {D : Type*} [Category* D]

/-- Pointwise on germs. -/
def post (l : Filter T) (F : T → C ⥤ D) : Germs l C ⥤ Germs l D where
  obj x := ⟨fun t => (F t).obj (x.obj t)⟩
  map f := of fun t => (F t).map (rep f t)
  map_id x := by
    rw [id (x := (⟨_⟩ : Germs l D)), eq]
    exact rep_id.mono fun t h => by rw [h, Functor.map_id]
  map_comp f g := by
    rw [comp, eq]
    exact (rep_comp ..).mono fun t h => by rw [h, Functor.map_comp]

variable (F : T → C ⥤ D)

theorem post_of (f : Family x y) :
    (post l F).map (of f) = of (fun t => (F t).map (f t)) := by
  exact (eq ..).mpr ((rep_of f).mono fun t h => congrArg _ h)

theorem rep_post (f : x ⟶ y) :
    ∀ᶠ t in l, rep ((post l F).map f) t = (F t).map (rep f t) :=
  rep_of _

/-- Family of functors to germs. -/
def lift (l : Filter T) (F : T → C ⥤ D) : C ⥤ Germs l D where
  obj c := ⟨fun t => (F t).obj c⟩
  map f := of fun t => (F t).map f
  map_id x := by simp [id]
  map_comp f g := by simp [comp]

theorem rep_lift {x y : C} (f : x ⟶ y) :
    ∀ᶠ t in l, rep ((lift l F).map f) t = (F t).map f :=
  rep_of _

