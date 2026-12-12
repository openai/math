module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

/-- Constants in the stalk; defeq `spStalk` in Transcendence.Geo.QC.Scalar. -/
def Hom.spOs (π : X ⟶ Sp A) (x : X) : A →+* X.Os x :=
  (Pi.evalRingHom X.Os x).comp π.spCoord

lemma Hom.spOs_apply (π : X ⟶ Sp A) (x : X) (a : A) : π.spOs x a = π.spCoord a x := rfl

lemma Hom.pt_ptOs_sp (π : X ⟶ Sp A) (x : X) : π.pt (X.ptOs x) = Sp.pt (π.spOs x) := by
  rw [show π.spOs x = (π.pt (X.ptOs x)).toRingHom by
    ext; exact π.spCoord_apply .., Sp.pt_toRingHom]

variable (X) [IsIntegral X]

/-- Function field. -/
def Fn : Type := X.Os (genericPoint X)

instance : Field X.Fn := inferInstanceAs (Field X.functionField)

def ptFn : X.pt X.Fn := X.ptOs (genericPoint X)

/-- Generic evaluation of a raw section. -/
def atGen : X.Raw →+* X.Fn := Pi.evalRingHom X.Os (genericPoint X)

def toFn (x : X) : X.Os x →+* X.Fn :=
  algebraMap (X.presheaf.stalk x) X.functionField

instance (x : X) : Algebra (X.Os x) X.Fn := (X.toFn x).toAlgebra

lemma algebraMap_fn (x : X) : algebraMap (X.Os x) X.Fn = X.toFn x := rfl

instance (x : X) : IsFractionRing (X.Os x) X.Fn :=
  inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)

lemma toFn_injective (x : X) : Function.Injective (X.toFn x) :=
  IsFractionRing.injective (X.Os x) X.Fn

lemma atGen_apply (s : X.Raw) : X.atGen s = s (genericPoint X) := rfl

lemma support_ptFn : X.ptFn.support = genericPoint X :=
  pt.support_ptOs _

lemma eval_ptFn (s : X.Raw) : X.ptFn.eval s = X.atGen s :=
  pt.eval_ptOs _ _

lemma ptFn_map_injective :
    Function.Injective (X.ptFn.map (B := A)) :=
  ptOs_map_injective _

lemma map_toFn (x : X) : (X.ptOs x).map (X.toFn x) = X.ptFn := by
  apply pt.ext
  exact SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)

instance : IsDominant X.ptFn.hom := by
  rw [isDominant_iff]
  intro y
  exact ((genericPoint_spec X).specializes trivial).mem_closed isClosed_closure
    (subset_closure ⟨_, X.support_ptFn⟩)

variable {X}

lemma RegAt.toFn {x : X} {s : X.Raw} (h : X.RegAt x s) :
    X.toFn x (s x) = X.atGen s := by
  rw [← pt.eval_ptOs x s, ← pt.eval_map_of_reg _ _ _ (by rwa [pt.support_ptOs]), map_toFn,
    eval_ptFn]

def pt.evalFn [IsLocalRing A] (x : X.pt A) (h : x.support = genericPoint X) :
    X.Fn →+* A :=
  x.evalOs' _ h

lemma pt.map_evalFn [IsLocalRing A] (x : X.pt A) (h : x.support = genericPoint X) :
    X.ptFn.map (x.evalFn h) = x :=
  x.ptOs_map_evalOs' _ _

namespace Hom

def spFn (π : X ⟶ Sp A) : A →+* X.Fn := π.spOs _

lemma spFn_apply (π : X ⟶ Sp A) (a : A) : π.spFn a = X.atGen (π.spCoord a) := rfl

lemma toFn_spOs (π : X ⟶ Sp A) (x : X) (a : A) :
    X.toFn x (π.spOs x a) = π.spFn a :=
  (π.regAt_spCoord a x).toFn

lemma pt_ptFn_sp (π : X ⟶ Sp A) : π.pt X.ptFn = Sp.pt π.spFn := π.pt_ptOs_sp _

@[reassoc]
lemma ptFn_comp_sp (π : X ⟶ Sp A) : X.ptFn.hom ≫ π = Sp.map π.spFn :=
  congrArg Scheme.pt.hom π.pt_ptFn_sp

lemma spFn_comp_map (π : X ⟶ Sp A) (i : B →+* A) (b : B) :
    (π ≫ Sp.map i).spFn b = π.spFn (i b) :=
  congrArg X.atGen (π.spCoord_comp_map _ b)

lemma genericPoint_map {X : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

variable [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

def mapFn : Y.Fn →+* X.Fn :=
  (f.pt X.ptFn).evalFn (by rw [Scheme.pt.support_pt, support_ptFn, f.genericPoint_map])

lemma pt_ptFn : f.pt X.ptFn = Y.ptFn.map f.mapFn :=
  (Scheme.pt.map_evalFn ..).symm

@[reassoc]
lemma ptFn_comp : X.ptFn.hom ≫ f = Sp.map f.mapFn ≫ Y.ptFn.hom :=
  congrArg Scheme.pt.hom f.pt_ptFn

open Scheme.pt

lemma mapFn_toFn (x : X) (a : Y.Os (f x)) :
    f.mapFn (Y.toFn (f x) a) = X.toFn x (f.mapOs x a) := by
  suffices f.mapFn.comp (Y.toFn (f x)) = (X.toFn x).comp (f.mapOs x) from
    DFunLike.congr_fun this a
  apply ptOs_map_injective
  rw [← map_map, map_toFn, ← map_map, ← pt_ptOs, ← pt_map, map_toFn, pt_ptFn]

lemma atGen_rawMap (s : Y.Raw) : X.atGen (f.rawMap s) = f.mapFn (Y.atGen s) := by
  rw [← eval_ptFn, ← eval_pt, pt_ptFn, eval_map, eval_ptFn]

lemma spFn_comp (π : Y ⟶ Sp A) (a : A) :
    (f ≫ π).spFn a = f.mapFn (π.spFn a) := by
  rw [spFn_apply, comp_spCoord, atGen_rawMap, spFn_apply]

lemma mapFn_id (X : Scheme.{0}) [IsIntegral X] :
    mapFn (𝟙 X) = RingHom.id X.Fn := by
  apply X.ptFn_map_injective
  rw [← pt_ptFn, pt_id, Scheme.pt.map_id]

lemma mapFn_comp [IsIntegral Z] (g : Y ⟶ Z) [IsDominant g] :
    (f ≫ g).mapFn = f.mapFn.comp g.mapFn := by
  apply Z.ptFn_map_injective
  rw [← pt_ptFn, pt_comp, pt_ptFn, pt_map, pt_ptFn, map_map]

end Hom
end AlgebraicGeometry.Scheme
