module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull

/-!
# Direct image of coefficient systems

`f.pushCoeffs A` for a map of diagrams of sites. Mirrors `Geom.pushCx`:
`counitCoeffs`, `intoPush`, transformation across commuting squares
(`Coeffs.Arrow.push`). All arrows in these constructions are
objectwise given by the corresponding `CxSh` arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {J : Type*} [Category* J]
variable {S : Sites J} {T : Sites J} {R : Sites J}

namespace Sites.Map

variable (f : S.Map T)

section
variable (A : Coeffs S)

/-- Direct image of a coefficient system. -/
@[implicit_reducible]
def pushCoeffs : Coeffs T where
  obj i := (f.app i).pushCx (A.obj i)
  move e := ((A.map e).push _ _ _ (f.naturality e)).hom
  move_id i := by
    refine CxSh.Arrow.push_unique (A.map (𝟙 i)) (f.naturality _) _ (T.map_id i).symm ?_
    rw [A.map_id, CxSh.Arrow.id_comp, CxSh.Arrow.comp_id]
  move_comp e e' := by
    have hh := CxSh.Arrow.push_comp (A.map e) (A.map e')
      (f.naturality e) (f.naturality e')
    refine Eq.trans ?_ hh.symm
    change ((A.map _).push _ _ _ (f.naturality (e ≫ e'))) = _
    apply CxSh.Arrow.push_congr (A.map_comp e e') (T.map_comp e e')

lemma pushCoeffs_obj (i) : (f.pushCoeffs A).obj i = (f.app i).pushCx (A.obj i) := rfl

lemma pushCoeffs_map {i j} (e : i ⟶ j) :
    (f.pushCoeffs A).map e =
      (A.map e).push _ _ _ (f.naturality e) := rfl

@[implicit_reducible]
def counitCoeffs : (f.pushCoeffs A).Arrow A where
  app i := (f.app i).counitCx (A.obj i)
  naturality e := (CxSh.Arrow.counit_push (A.map e) (f.naturality e)).symm

lemma counitCoeffs_app (i) :
    (f.counitCoeffs A).app i = (f.app i).counitCx (A.obj i) := rfl

@[simp] lemma counitCoeffs_base : (f.counitCoeffs A).base = f := rfl

variable [A.Scalar K]

instance : (f.pushCoeffs A).Scalar K where
  scalar i := inferInstanceAs (((f.app i).pushCx (A.obj i)).Scalar K)
  linear e := (A.linear_map e).push (f.naturality e)

lemma counitCoeffs_linear : (f.counitCoeffs A).Linear K :=
  fun i => (f.app i).counitCx_linear (A.obj i)

end

variable {A : Coeffs S} {B : Coeffs R}

lemma intoPush_ext {u v : B.Arrow (f.pushCoeffs A)} (h : u.base = v.base)
    (h' : (f.counitCoeffs A).comp u = (f.counitCoeffs A).comp v) : u = v := by
  ext i
  exact (f.app i).intoPush_ext (congrArg (fun g => g.app i) h)
    (congrArg (fun a => a.app i) h')

variable (g : T.Map R)

@[implicit_reducible]
def intoPush (u : B.Arrow A) (h : u.base = g.comp f) : B.Arrow (f.pushCoeffs A) where
  app i := (f.app i).intoPush (g.app i) (u.app i) (congrArg (fun k => k.app i) h)
  naturality {i j} e := by
    apply (f.app i).intoPush_ext
    · exact (g.naturality e).symm
    · erw [pushCoeffs_map, ← CxSh.Arrow.comp_assoc, CxSh.Arrow.counit_push,
        CxSh.Arrow.comp_assoc, Geom.counit_intoPush,
        ← CxSh.Arrow.comp_assoc, Geom.counit_intoPush, u.naturality]

lemma intoPush_app (u : B.Arrow A) (h : u.base = g.comp f) (i) :
    (f.intoPush g u h).app i =
      (f.app i).intoPush (g.app i) (u.app i) (congrArg (fun k => k.app i) h) := rfl

lemma intoPush_base (u : B.Arrow A) (h) : (f.intoPush g u h).base = g := rfl

lemma counit_intoPush (u : B.Arrow A) (h : u.base = g.comp f) :
    (f.counitCoeffs A).comp (f.intoPush g u h) = u := by
  ext i
  exact Geom.counit_intoPush ..

lemma intoPush_unique (u : B.Arrow A) (h : u.base = g.comp f)
    (v : B.Arrow (f.pushCoeffs A)) (hv : v.base = g)
    (e : (f.counitCoeffs A).comp v = u) : f.intoPush g u h = v :=
  f.intoPush_ext hv.symm ((f.counit_intoPush g u h).trans e.symm)

lemma semilinear_of_counit [B.Scalar K] [A.Scalar L] {σ : K →+* L}
    {u : B.Arrow (f.pushCoeffs A)} (h : ((f.counitCoeffs A).comp u).Semilinear σ) :
    u.Semilinear σ :=
  fun i => (f.app i).semilinear_of_counit (h i)

end Sites.Map

namespace Coeffs

namespace Arrow

variable {S' : Sites J} {S'' : Sites J} {T' : Sites J} {T'' : Sites J}
variable {A : Coeffs S} {B : Coeffs S'} {C : Coeffs S''}

/-- Direct image map over commuting squares; often called base change. -/
@[implicit_reducible]
def push (u : A.Arrow B) (f : Sites.Map S T) (g : Sites.Map S' T') (i : Sites.Map T' T)
    (h : i.comp g = f.comp u.base) :
    (f.pushCoeffs A).Arrow (g.pushCoeffs B) :=
  g.intoPush i (u.comp (f.counitCoeffs A)) h.symm

variable {f : Sites.Map S T} {g : Sites.Map S' T'} {k : Sites.Map S'' T''}
variable {i : Sites.Map T' T} {j : Sites.Map T'' T'}

lemma push_base (u : A.Arrow B) (h) : (u.push f g i h).base = i := rfl

lemma push_app (u : A.Arrow B) (h : i.comp g = f.comp u.base) (a) :
    (u.push f g i h).app a =
      (u.app a).push (f.app a) (g.app a) (i.app a) (congrArg (fun l => l.app a) h) := rfl

lemma counit_push (u : A.Arrow B) (h) :
    (g.counitCoeffs B).comp (u.push f g i h) = u.comp (f.counitCoeffs A) :=
  g.counit_intoPush ..

lemma push_unique (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    (v : (f.pushCoeffs A).Arrow (g.pushCoeffs B)) (hv : v.base = i)
    (he : (g.counitCoeffs B).comp v = u.comp (f.counitCoeffs A)) :
    u.push f g i h = v :=
  g.intoPush_unique _ _ _ _ hv he

lemma push_congr {u u' : A.Arrow B} {i' : Sites.Map T' T}
    (hu : u = u') (hi : i = i') (h h') :
    u.push f g i h = u'.push f g i' h' := by subst_vars; rfl

@[simp] lemma push_id (h) : (id A).push f f (.id _) h = id _ :=
  push_unique _ _ _ rfl (by simp)

lemma push_comp (v : B.Arrow C) (u : A.Arrow B)
    (hv : j.comp k = g.comp v.base) (hu : i.comp g = f.comp u.base) :
    (v.push g k j hv).comp (u.push f g i hu) =
      (v.comp u).push f k (i.comp j)
        (by rw [Sites.Map.comp_assoc, hv, ← Sites.Map.comp_assoc, hu, Sites.Map.comp_assoc]; rfl) := by
  refine (push_unique _ _ _ rfl ?_).symm
  rw [← comp_assoc, counit_push, comp_assoc, counit_push, comp_assoc]

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (hu : u.Semilinear σ) (h) :
    (u.push f g i h).Semilinear σ :=
  g.semilinear_of_counit (by
    rw [counit_push]
    exact hu.comp (f.counitCoeffs_linear A).semi)

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (hu : u.Linear K) (h) : (u.push f g i h).Linear K :=
  hu.semi.push h

end Arrow

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}
variable (f : S.Map T)

def push (u : A.Hom B) (f : S.Map T) : (f.pushCoeffs A).Hom (f.pushCoeffs B) :=
  ofSquare (fun i => (u.app i).push (f.app i)) (by
    intro i j e
    rw [CxSh.Hom.arrow_push, CxSh.Hom.arrow_push]
    exact (u.arrow.push f f (.id _) ((f.id_comp).trans (f.comp_id).symm)).naturality e)

lemma push_app (u : A.Hom B) (i) :
    (u.push f).app i = (u.app i).push (f.app i) := rfl

lemma counit_push (u : A.Hom B) :
    (f.counitCoeffs B).comp (u.push f).arrow = u.arrow.comp (f.counitCoeffs A) := by
  ext i; exact (u.app i).counit_push (f.app i)

lemma arrow_push (u : A.Hom B) :
    (u.push f).arrow = u.arrow.push f f (.id _) (f.id_comp.trans f.comp_id.symm) :=
  (u.arrow.push_unique _ _ rfl (u.counit_push f)).symm

@[simp] lemma push_id : (id A).push f = id _ :=
  arrow_injective (by rw [arrow_push]; exact Arrow.push_id _)

lemma push_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).push f = (v.push f).comp (u.push f) :=
  ext fun _ => CxSh.Hom.push_comp ..

@[simp] lemma push_zero : (0 : A.Hom B).push f = 0 :=
  ext fun _ => CxSh.Hom.push_zero ..

@[simp] lemma push_add (u v : A.Hom B) : (u+v).push f = u.push f + v.push f :=
  ext fun _ => CxSh.Hom.push_add ..

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (hu : u.Semilinear σ) : (u.push f).Semilinear σ := by
  change (u.push f).arrow.Semilinear σ
  rw [arrow_push]
  exact hu.arrow.push _

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K) :
    (u.push f).Linear K := hu.semi.push f

end Hom

end Coeffs

namespace Sites.Map

variable (f : S.Map T)
variable {A : Coeffs S} {B : Coeffs T}

/-- Arrow as hom into a direct image. -/
def liftPush (u : B.Arrow A) (h : u.base = f) : B.Hom (f.pushCoeffs A) :=
  (f.intoPush (.id T) u (h.trans f.id_comp.symm)).vertical rfl

lemma counit_liftPush (u : B.Arrow A) (h) :
    (f.counitCoeffs A).comp (f.liftPush u h).arrow = u := by
  erw [liftPush, Coeffs.Arrow.vertical_arrow, counit_intoPush]

lemma liftPush_semilinear [B.Scalar K] [A.Scalar L] {σ : K →+* L}
    {u : B.Arrow A} (h) (hu : u.Semilinear σ) : (f.liftPush u h).Semilinear σ := by
  change (f.liftPush u h).arrow.Semilinear σ
  exact f.semilinear_of_counit (by rwa [counit_liftPush])

lemma liftPush_linear [B.Scalar K] [A.Scalar K]
    {u : B.Arrow A} (h) (hu : u.Linear K) : (f.liftPush u h).Linear K :=
  f.liftPush_semilinear h hu.semi

end Sites.Map

end OAI.NumberTheory.Transcendence
