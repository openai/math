module

public import OAI.NumberTheory.Langlands.PPHom
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Hom.Bounded
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Isomorphisms of PP systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP

variable {C : Ac}

/-- An order isomorphism respecting positive primitive operations.
Equivalent axiom: identification of arrow-incidence. -/
structure Identification (S T : PP C) where
  iso (X : C) : S.pred X ≃o T.pred X
  inc : ∀ {X Y} (f : Mor X Y) (p q),
    T.map f (iso _ p) ≤ iso _ q ↔ S.map f p ≤ q

namespace Identification

variable {S T U : PP C} (e : Identification S T) {X Y : C}

def refl (S : PP C) : Identification S S where
  iso _ := .refl _
  inc _ _ _ := .rfl

def symm : Identification T S where
  iso X := (e.iso X).symm
  inc _ _ _ := by rw [← e.inc]; simp

def trans (d : Identification T U) : Identification S U where
  iso X := (e.iso X).trans (d.iso X)
  inc f _ _ := (d.inc f ..).trans (e.inc f ..)

@[simp] theorem iso_refl (S : PP C) (X : C) :
    (refl S).iso X = .refl _ := rfl

@[simp] theorem iso_symm (X : C) :
    e.symm.iso X = (e.iso X).symm := rfl

@[simp] theorem iso_trans (d : Identification T U) (X : C) :
    (e.trans d).iso X = (e.iso X).trans (d.iso X) := rfl

@[simp] theorem iso_map (f : Mor X Y) (p) :
    e.iso Y (S.map f p) = T.map f (e.iso X p) := by
  refine eq_of_forall_ge_iff fun q => ?_
  obtain ⟨q,rfl⟩ := (e.iso Y).surjective q
  rw [(e.iso Y).le_iff_le, e.inc]

@[simp] theorem iso_pre (f : Mor X Y) (q) :
    e.iso X (S.pre f q) = T.pre f (e.iso Y q) := by
  refine eq_of_forall_le_iff fun p => ?_
  obtain ⟨p,rfl⟩ := (e.iso X).surjective p
  rw [(e.iso X).le_iff_le, ← S.map_le_iff, ← T.map_le_iff, e.inc]

@[simp] theorem iso_symm_map (f : Mor X Y) (p) :
    (e.iso Y).symm (T.map f p) = S.map f ((e.iso X).symm p) :=
  e.symm.iso_map ..

@[simp] theorem iso_symm_pre (f : Mor X Y) (q) :
    (e.iso X).symm (T.pre f q) = S.pre f ((e.iso Y).symm q) :=
  e.symm.iso_pre ..

def toHom : S.Hom T where
  app := e.iso _
  app_bot := by simp
  app_top := by simp
  app_inf := by simp
  app_sup := by simp
  app_map := e.iso_map
  app_pre := e.iso_pre

@[simp] theorem toHom_app (p : S.pred X) : e.toHom p = e.iso X p := rfl

end Identification
end OAI.NumberTheory.Langlands.PP
