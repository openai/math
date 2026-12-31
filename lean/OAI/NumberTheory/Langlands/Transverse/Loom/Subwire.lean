module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Realized predicates bounded by a subobject

This is used to redo a projection estimate on short slices of a
realization, e.g. in a window of depth ε.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

universe u

/-- An additive functor into an abelian category with right predicate cylinders. -/
structure Loom (B C : Ac.{u}) [Tensor B] [Abel C] where
  F : AF B C
  pp : TensorPP F.pp.toRawPP

namespace Loom

variable {B C : Ac.{u}} [Tensor B] [Abel C] (w : Loom B C)
variable {X X' Y : B}

def cyl (Y : B) (U : Sb (w.F X)) : Sb (w.F (X ⊗ₒ Y)) :=
  w.pp.cyl Y U

def lcyl (X : B) (U : Sb (w.F Y)) : Sb (w.F (X ⊗ₒ Y)) :=
  (w.F.map (tBraid Y X).hom).push (w.cyl X U)

theorem cyl_mono (Y : B) : Monotone (w.cyl (X := X) Y) :=
  w.pp.cyl_mono _

theorem cyl_inf (Y : B) (U V : Sb (w.F X)) : w.cyl Y (U ⊓ V) = w.cyl Y U ⊓ w.cyl Y V :=
  w.pp.cyl_inf _ _ _

theorem cyl_push (Y : B) (f : Mor X X') (U : Sb (w.F X)) :
    w.cyl Y ((w.F.map f).push U) = (w.F.map (f ▷ₐ Y)).push (w.cyl Y U) :=
  w.pp.cyl_map _ _ _

theorem cyl_pull (Y : B) (f : Mor X X') (U : Sb (w.F X')) :
    w.cyl Y ((w.F.map f).pull U) = (w.F.map (f ▷ₐ Y)).pull (w.cyl Y U) :=
  w.pp.cyl_pre _ _ _

structure Shrink where
  cut (X : B) : Sb (w.F X)
  sends {X Y : B} (f : Mor X Y) : (w.F.map f).Sends (cut X) (cut Y)
  stable (X Y : B) : w.cyl Y (cut X) = cut (X ⊗ₒ Y)

namespace Shrink

variable {w} (s : w.Shrink)

@[implicit_reducible]
def G : AF B C where
  obj X := (s.cut X).obj
  map f := (s.sends f).restrict
  map_aid X := by
    apply (s.cut X).incl_monic.cancel.mp
    simp
  map_seq {X Y Z} f g := by
    apply (s.cut Z).incl_monic.cancel.mp
    rw [Mor.seq_assoc,Mor.Sends.restrict_incl,Mor.Sends.restrict_incl,
      ← Mor.seq_assoc _ (Sb.incl _) _,Mor.Sends.restrict_incl,Mor.seq_assoc,AF.map_seq]
  map_add {X Y} f g := by
    apply (s.cut Y).incl_monic.cancel.mp
    rw [Mor.add_seq,Mor.Sends.restrict_incl,Mor.Sends.restrict_incl,Mor.Sends.restrict_incl,
        AF.map_add,Mor.seq_add]

def i (X : B) : Mor (s.G X) (w.F X) := (s.cut X).incl

theorem monic (X : B) : (s.i X).Monic := (s.cut X).incl_monic

theorem range (X : B) : (s.i X).range = s.cut X := (s.cut X).range_incl

theorem square (f : Mor X Y) : s.G.map f ≫ₐ s.i Y = s.i X ≫ₐ w.F.map f :=
  (s.sends f).restrict_incl

theorem map (f : Mor X Y) (U : Sb (s.G X)) :
    (s.i Y).push ((s.G.map f).push U) = (w.F.map f).push ((s.i X).push U) := by
  rw [← Mor.seq_push, square,Mor.seq_push]

theorem pre (f : Mor X Y) (U : Sb (s.G Y)) :
    (s.i X).push ((s.G.map f).pull U) =
      (w.F.map f).pull ((s.i Y).push U) ⊓ s.cut X := by
  symm
  rw [← s.range, ← Mor.push_pull, ← Mor.seq_pull, ← square, Mor.seq_pull,
      (s.monic Y).pull_push]

def small (Y : B) (U : Sb (s.G X)) : Sb (s.G (X ⊗ₒ Y)) :=
  (s.i _).pull (w.cyl Y ((s.i X).push U))

private theorem push_small (Y : B) (U : Sb (s.G X)) :
    (s.i _).push (small s Y U) = w.cyl Y ((s.i X).push U) := by
  rw [small,Mor.push_pull,s.range,← s.stable]
  have h : (s.i X).push U ≤ s.cut X := by
    rw [← s.range, ← Mor.push_top]; exact Mor.push_mono _ le_top
  exact inf_eq_left.mpr (w.cyl_mono Y h)

def loom : Loom B C where
  F := s.G
  pp := {
    cyl Y _ U := s.small Y U
    cyl_top Y X := by
      apply (s.monic _).push_injective
      erw [push_small,Mor.push_top,Mor.push_top,s.range,s.range,s.stable]
    cyl_bot Y X := by
      apply (s.monic _).push_injective
      erw [push_small,Mor.push_bot,Mor.push_bot]
      exact w.pp.cyl_bot Y
    cyl_sup Y X U V := by
      apply (s.monic _).push_injective
      erw [push_small,Mor.push_sup,Mor.push_sup,push_small,push_small]
      exact w.pp.cyl_sup ..
    cyl_inf Y X U V := by
      apply (s.monic _).push_injective
      erw [push_small,(s.monic _).push_inf,(s.monic _).push_inf,push_small,push_small,cyl_inf]
    cyl_map Y X Z f U := by
      apply (s.monic _).push_injective
      change _ = (s.i _).push ((s.G.map _).push _)
      rw [push_small,s.map,push_small,← cyl_push]
      erw [s.map f]
    cyl_pre Y X Z f U := by
      apply (s.monic _).push_injective
      change _ = (s.i _).push ((s.G.map _).pull _)
      rw [push_small,s.pre,push_small,← cyl_pull]
      erw [s.pre f,cyl_inf,s.stable]
    cyl_nat {X Y Y'} g U := by
      apply (s.monic _).push_le_push.mp
      change (s.i _).push ((s.G.map _).push _) ≤ _
      rw [s.map,push_small,push_small]
      exact w.pp.cyl_nat ..
    cyl_assoc {X} U Y Z := by
      apply (s.monic _).push_injective
      change (s.i _).push ((s.G.map _).push _) = _
      rw [s.map,push_small,push_small,push_small]
      exact w.pp.cyl_assoc ..
    cyl_unit {X} U := by
      apply (s.monic _).push_injective
      change (s.i _).push ((s.G.map _).push _) = _
      rw [s.map,push_small]
      exact w.pp.cyl_unit ..
  }

theorem push_cyl (Y : B) (U : Sb (s.G X)) :
    (s.i _).push (s.loom.cyl Y U) = w.cyl Y ((s.i X).push U) :=
  push_small ..

theorem push_lcyl (X : B) (U : Sb (s.G Y)) :
    (s.i _).push (s.loom.lcyl X U) = w.lcyl X ((s.i Y).push U) := by
  change (s.i _).push ((s.G.map _).push (s.loom.cyl _ _)) = _
  erw [s.map,push_cyl]; rfl

end Shrink
end Loom
end OAI.NumberTheory.Langlands.Transverse
