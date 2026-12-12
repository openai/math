module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushDiagram
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG

/-!
# Derived direct image of coefficient systems

`f.Rpush A`, `f.Rcounit A`, `u.Rpush`, `f.Radjoint`.
Objectwise constructions and naturality properties mirroring `Topos.Rpush`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J}
  {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Sites.Map
variable (f : Sites.Map S T) (A : Coeffs S)

abbrev Rpush : Coeffs T := f.pushCoeffs A.god

abbrev Rcounit : (f.Rpush A).Arrow A.god := f.counitCoeffs A.god

abbrev pushToR : (f.pushCoeffs A).Hom (f.Rpush A) :=
  A.augment.push f

lemma Rcounit_pushToR :
    (f.Rcounit A).comp (f.pushToR A).arrow =
      A.augment.arrow.comp (f.counitCoeffs A) :=
  A.augment.counit_push f

lemma linear_pushToR [A.Scalar K] : (f.pushToR A).Linear K :=
  A.augment_linear.push f

end Sites.Map

namespace Coeffs

namespace Arrow

variable {S' : Sites J} {S'' : Sites J} {T' : Sites J} {T'' : Sites J}
variable {A : Coeffs S} {B : Coeffs S'} {C : Coeffs S''}

/-- Derived direct image over a square (base change). -/
@[implicit_reducible]
def Rpush (u : A.Arrow B) (f : Sites.Map S T) (g : Sites.Map S' T') (i : Sites.Map T' T)
    (h : i.comp g = f.comp u.base) :
    (f.Rpush A).Arrow (g.Rpush B) :=
  u.god.push f g i h

variable {f : Sites.Map S T} {g : Sites.Map S' T'} {k : Sites.Map S'' T''}
variable {i : Sites.Map T' T} {j : Sites.Map T'' T'}

lemma Rpush_base (u : A.Arrow B) (h) : (u.Rpush f g i h).base = i := rfl

lemma Rcounit_Rpush (u : A.Arrow B) (h) :
    (g.Rcounit B).comp (u.Rpush f g i h) = u.god.comp (f.Rcounit A) :=
  u.god.counit_push h

lemma Rpush_congr {u u' : A.Arrow B} {i' : Sites.Map T' T}
    (hu : u = u') (hi : i = i') (h h') :
    u.Rpush f g i h = u'.Rpush f g i' h' := by subst_vars; rfl

@[simp] lemma Rpush_id (h) : (id A).Rpush f f (.id _) h = id _ :=
  (push_congr god_id rfl h h).trans (push_id (A := A.god) h)

lemma Rpush_comp (v : B.Arrow C) (u : A.Arrow B)
    (hv : j.comp k = g.comp v.base) (hu : i.comp g = f.comp u.base) :
    (v.Rpush g k j hv).comp (u.Rpush f g i hu) =
      (v.comp u).Rpush f k (i.comp j)
        (by rw [Sites.Map.comp_assoc, hv, ← Sites.Map.comp_assoc, hu, Sites.Map.comp_assoc]; rfl) :=
  (push_comp v.god u.god hv hu).trans (push_congr (god_comp v u).symm rfl _ _)

lemma Semilinear.Rpush [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (hu : u.Semilinear σ) (h) :
    (u.Rpush f g i h).Semilinear σ := hu.god.push h

lemma Linear.Rpush [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (hu : u.Linear K) (h) : (u.Rpush f g i h).Linear K :=
  hu.semi.Rpush h

lemma pushToR (u : A.Arrow B) (h) :
    (g.pushToR B).arrow.comp (u.push f g i h) =
      (u.Rpush f g i h).comp (f.pushToR A).arrow := by
  refine g.intoPush_ext
    ((Sites.Map.comp_id i).trans (Sites.Map.id_comp i).symm) ?_
  rw [← comp_assoc, Sites.Map.Rcounit_pushToR,
      comp_assoc, counit_push, ← comp_assoc, u.augment,
      comp_assoc, ← Sites.Map.Rcounit_pushToR, ← comp_assoc, ← Rcounit_Rpush, comp_assoc]

end Arrow

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}
variable (f : Sites.Map S T)

def Rpush (u : A.Hom B) (f : Sites.Map S T) : (f.Rpush A).Hom (f.Rpush B) :=
  u.god.push f

lemma Rcounit_Rpush (u : A.Hom B) :
    (f.Rcounit B).comp (u.Rpush f).arrow = u.god.arrow.comp (f.Rcounit A) :=
  u.god.counit_push f

lemma arrow_Rpush (u : A.Hom B) :
    (u.Rpush f).arrow =
      u.arrow.Rpush f f (.id _) ((Sites.Map.id_comp f).trans (Sites.Map.comp_id f).symm) :=
  (u.god.arrow_push f).trans (Arrow.push_congr u.arrow_god rfl _ _)

@[simp] lemma Rpush_id : (id A).Rpush f = id _ := by
  rw [Rpush, god_id, push_id]

lemma Rpush_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).Rpush f = (v.Rpush f).comp (u.Rpush f) := by
  rw [Rpush, god_comp]
  exact push_comp ..

@[simp] lemma Rpush_zero : (0 : A.Hom B).Rpush f = 0 := by
  rw [Rpush, god_zero, push_zero]

lemma Rpush_add (u v : A.Hom B) : (u+v).Rpush f = u.Rpush f + v.Rpush f := by
  rw [Rpush, god_add]
  exact push_add ..

lemma Semilinear.Rpush [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (hu : u.Semilinear σ) :
    (u.Rpush f).Semilinear σ := hu.god.push f

lemma Linear.Rpush [A.Scalar K] [B.Scalar K] {u : A.Hom B}
    (hu : u.Linear K) : (u.Rpush f).Linear K :=
  hu.semi.Rpush f

lemma pushToR (u : A.Hom B) :
    (f.pushToR B).comp (u.push f) =
      (u.Rpush f).comp (f.pushToR A) := by
  rw [Sites.Map.pushToR, ← push_comp, u.augment]
  exact push_comp ..

end Hom

lemma push_smulMap (A : Coeffs S) (f : Sites.Map S T) [A.Scalar K] (r : K) :
    (A.smulMap r).push f = (f.pushCoeffs A).smulMap r :=
  Hom.ext fun i => CxSh.push_smulMap (A.obj i) (f.app i) r

lemma Rpush_smulMap (A : Coeffs S) (f : Sites.Map S T) [A.Scalar K] (r : K) :
    (A.smulMap r).Rpush f = (f.Rpush A).smulMap r := by
  rw [Hom.Rpush, A.god_smulMap, push_smulMap]

end Coeffs

namespace Sites.Map

variable (f : S.Map T) (A : Coeffs S)

lemma Rpush_obj (i) : (f.Rpush A).obj i = (f.app i).Rpush (A.obj i) := rfl

lemma Rpush_map {i j} (e : i ⟶ j) :
    (f.Rpush A).map e = (A.map e).Rpush _ _ _ (f.naturality e) := rfl

lemma Rcounit_app (i) : (f.Rcounit A).app i = (f.app i).Rcounit (A.obj i) := rfl

lemma Rcounit_base : (f.Rcounit A).base = f := rfl

lemma linear_Rcounit [A.Scalar K] : (f.Rcounit A).Linear K :=
  f.counitCoeffs_linear A.god

end Sites.Map

namespace Coeffs.Arrow

variable {S' : Sites J} {T' : Sites J} {A : Coeffs S} {B : Coeffs S'}
variable {f : S.Map T} {g : S'.Map T'} {i : T'.Map T}

lemma Rpush_app (u : A.Arrow B) (h : i.comp g = f.comp u.base) (j) :
    (u.Rpush f g i h).app j =
      (u.app j).Rpush (f.app j) (g.app j) (i.app j) (congrArg (fun v => v.app j) h) := rfl

end Coeffs.Arrow

namespace Coeffs.Hom

variable {A : Coeffs S} {B : Coeffs S} (f : S.Map T)

lemma Rpush_app (u : A.Hom B) (i) :
    (u.Rpush f).app i = (u.app i).Rpush (f.app i) := rfl

end Coeffs.Hom

namespace Sites.Map

variable (f : S.Map T) {A : Coeffs S} {B : Coeffs T}

lemma liftPush_app (u : B.Arrow A) (h : u.base = f) (i) :
    (f.liftPush u h).app i =
      (f.app i).adjoint (u.app i) (congrArg (fun v => v.app i) h) := by
  refine CxSh.Hom.arrow_injective ((f.app i).intoPush_ext rfl ?_)
  erw [Geom.counit_adjoint]

/-- A representative of the derived adjoint of an actual arrow. -/
def Radjoint (u : B.Arrow A) (h : u.base = f) : B.Hom (f.Rpush A) :=
  (f.pushToR A).comp (f.liftPush u h)

lemma Radjoint_app (u : B.Arrow A) (h : u.base = f) (i) :
    (f.Radjoint u h).app i =
      (f.app i).Radjoint (u.app i) (congrArg (fun v => v.app i) h) := by
  rw [Radjoint, Coeffs.Hom.comp_app, liftPush_app]
  rfl

lemma Rcounit_Radjoint (u : B.Arrow A) (h : u.base = f) :
    (f.Rcounit A).comp (f.Radjoint u h).arrow = A.augment.arrow.comp u := by
  rw [Radjoint, Coeffs.Hom.comp_arrow, ← Coeffs.Arrow.comp_assoc, Rcounit_pushToR,
    Coeffs.Arrow.comp_assoc, counit_liftPush]

lemma Radjoint_semilinear [B.Scalar K] [A.Scalar L] {σ : K →+* L}
    {u : B.Arrow A} (h : u.base = f) (hu : u.Semilinear σ) :
    (f.Radjoint u h).Semilinear σ :=
  (f.linear_pushToR A).semi.comp (f.liftPush_semilinear h hu)

lemma Radjoint_linear [B.Scalar K] [A.Scalar K]
    {u : B.Arrow A} (h : u.base = f) (hu : u.Linear K) :
    (f.Radjoint u h).Linear K :=
  (f.linear_pushToR A).comp (f.liftPush_linear h hu)

lemma Radjoint_square
    {S' : Sites J} {T' : Sites J} (f' : S'.Map T') {A' : Coeffs S'} {B' : Coeffs T'}
    {u : B.Arrow A} {u' : B'.Arrow A'} {a : A.Arrow A'} {b : B.Arrow B'}
    (h : u.base = f) (h' : u'.base = f') (e : a.comp u = u'.comp b)
    (eb : b.base.comp f' = f.comp a.base) :
    (a.Rpush f f' b.base eb).comp (f.Radjoint u h).arrow =
      (f'.Radjoint u' h').arrow.comp b := by
  refine f'.intoPush_ext ((id_comp b.base).trans (comp_id b.base).symm) ?_
  rw [← Coeffs.Arrow.comp_assoc, Coeffs.Arrow.Rcounit_Rpush, Coeffs.Arrow.comp_assoc,
    Rcounit_Radjoint, ← Coeffs.Arrow.comp_assoc, ← a.augment, Coeffs.Arrow.comp_assoc,
    e, ← Coeffs.Arrow.comp_assoc, ← Rcounit_Radjoint _ _ h', Coeffs.Arrow.comp_assoc]

end Sites.Map
end OAI.NumberTheory.Transcendence
