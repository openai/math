module

public import OAI.NumberTheory.Langlands.TriCat
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Products of TriCats
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits
open scoped ZeroObject

variable {I : Type} {C : I → TriCat}

section

local instance : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := by
    funext i
    exact Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := by
    funext i
    exact Preadditive.comp_add _ _ _ (f i) (g i) (h i)

lemma isZero_pi {X : ∀ i, C i} : IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact funext_iff

local instance : HasZeroObject (∀ i, C i) :=
  ⟨⟨fun _ => 0, isZero_pi.mpr (fun _ => isZero_zero _)⟩⟩

lemma isIso_pi {X Y : ∀ i, C i} {f : X ⟶ Y} (h : ∀ i, IsIso (f i)) : IsIso f :=
  ⟨(fun i => inv (f i)), funext (fun i => IsIso.hom_inv_id (f i)),
    funext (fun i => IsIso.inv_hom_id (f i))⟩

variable (C)

/-- The product as a TriCat. Triangles are defined pointwise. -/
def pi : TriCat where
  Obj := ∀ i, C i
  cat := inferInstance
  tri f g := ∀ i, (C i).tri (f i) (g i)
  comp' t := by exact funext (fun i => (t i).comp)
  of_iso' a b c t p q i := by
    exact (t i).of_iso (Pi.isoApp a i) (Pi.isoApp b i) (Pi.isoApp c i)
      (congrFun p i) (congrFun q i)
  iso₁' t z := by exact isIso_pi (fun i => (t i).iso₁ (isZero_pi.mp z i))
  iso₂' t z := by exact isIso_pi (fun i => (t i).iso₂ (isZero_pi.mp z i))
  cone f := by
    choose Z g t using fun i => (C i).cone (f i)
    exact ⟨Z, g, t⟩
  fiber g := by
    choose X f t using fun i => (C i).fiber (g i)
    exact ⟨X, f, t⟩
  susp' t s i := by
    have z := isZero_pi.mp (isZero_zero (∀ j, C j)) i
    exact ((t i).susp (s i)).tri.of_iso (.refl _) z.isoZero.symm (.refl _)
      (z.eq_of_tgt _ _) ((isZero_zero _).eq_of_src _ _)
  oct' t s r := by
    choose a b e p q using fun i => (t i).oct (s i) (r i)
    exact ⟨a, b, e, funext p, funext q⟩
  coct' t s r := by
    choose a b e p q using fun i => (t i).coct (s i) (r i)
    exact ⟨a, b, e, funext p, funext q⟩
  split X Z := by
    choose Y f g r s t p q using fun i => (C i).split (X i) (Z i)
    exact ⟨Y, f, g, r, s, t, funext p, funext q⟩

end

/-- Projection functor. -/
def proj (C : I → TriCat) (i : I) : pi C ⥤ C i :=
  Pi.eval (fun j => C j) i

lemma exact_proj (C : I → TriCat) (i : I) : Exact (proj C i) :=
  fun _ _ _ _ _ t => t i

lemma pi_tri {X Y Z : pi C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (pi C).tri f g ↔ ∀ i, (C i).tri (f i) (g i) :=
  Iff.rfl

lemma pi_ext {X Y Z : pi C} :
    (pi C).ext X Y Z ↔ ∀ i, (C i).ext (X i) (Y i) (Z i) := by
  refine ⟨fun e i => e.map (exact_proj C i), ?_⟩
  intro h
  choose f g t using h
  exact ⟨f, g, t⟩

variable {D : TriCat}

/-- Assemble a family of functors into a functor into the product. -/
def piLift (F : ∀ i, D ⥤ C i) : D ⥤ pi C :=
  CategoryTheory.Functor.pi' F

theorem exact_piLift {F : ∀ i, D ⥤ C i} (hf : ∀ i, Exact (F i)) : Exact (piLift F) :=
  fun _ _ _ _ _ t i => hf i t

end OAI.NumberTheory.Langlands.TriCat
