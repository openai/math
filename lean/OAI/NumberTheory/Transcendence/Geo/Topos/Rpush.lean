module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement

/-!
# Derived direct image

`f.Rpush A` is direct image of the Godement complex.
* `u.Rpush` has the same signature as ordinary `u.push`, in particular
  for arrows it is a **base-change arrow**, functorial in commuting
  squares.
* `f.leray A` goes from global cochains of A to global cochains
  of `f.Rpush A`.
* `Geom.composeR f g A` goes from the composite Rpush to iterated Rpush.

Here just definitions, maps, functoriality, identities of chain maps.
The bounded-below quasi-isomorphism statements will follow by acyclicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable {f : A.Hom B} {g : B.Hom C}

lemma qiso_id : (id A).Qiso := fun _ => Cx.Hom.qiso_id

lemma Qiso.comp (hg : g.Qiso) (hf : f.Qiso) : (g.comp f).Qiso :=
  fun p => (hg p).comp (hf p)

lemma Qiso.cancel_left (hg : g.Qiso) (h : (g.comp f).Qiso) : f.Qiso :=
  fun p => (hg p).cancel_left (h p)

lemma Qiso.cancel_right (hf : f.Qiso) (h : (g.comp f).Qiso) : g.Qiso :=
  fun p => (hf p).cancel_right (h p)

end Hom

namespace Arrow
variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

/-- Stalkwise quasi-isomorphism (pullback to target site's side). -/
def Qiso (u : A.Arrow B) : Prop :=
  ∀ p, (u.app p).Qiso

lemma qiso_id : (id A).Qiso := fun _ => Cx.Hom.qiso_id

lemma Qiso.comp (hv : v.Qiso) (hu : u.Qiso) : (v.comp u).Qiso :=
  fun p => (hv p).comp (hu _)

lemma Qiso.cancel_right (hu : u.Qiso) (h : (v.comp u).Qiso) : v.Qiso :=
  fun p => (hu _).cancel_right (h p)

lemma Qiso.cancel_surjective (hv : v.Qiso) (hs : Function.Surjective v.base)
    (h : (v.comp u).Qiso) : u.Qiso := by
  intro q
  obtain ⟨p,rfl⟩ := hs q
  exact (hv p).cancel_left (h p)

end Arrow

lemma Hom.Qiso.arrow {A : CxSh S} {B : CxSh S} {f : A.Hom B} (hf : f.Qiso) :
    f.arrow.Qiso := hf

lemma Hom.Qiso.cancel_arrow {A : CxSh S} {B : CxSh T} {C : CxSh T}
    {u : A.Arrow B} {g : B.Hom C} (hg : g.Qiso) (h : (g.arrow.comp u).Qiso) :
    u.Qiso :=
  hg.arrow.cancel_surjective Function.surjective_id h

end CxSh

namespace Geom
variable (f : Geom S T) (A : CxSh S)

abbrev Rpush : CxSh T := f.pushCx A.god

abbrev Rcounit : (f.Rpush A).Arrow A.god := f.counitCx A.god

abbrev pushToR : (f.pushCx A).Hom (f.Rpush A) :=
  A.augment.push f

lemma Rcounit_pushToR :
    (f.Rcounit A).comp (f.pushToR A).arrow =
      A.augment.arrow.comp (f.counitCx A) :=
  A.augment.counit_push f

lemma linear_pushToR [A.Scalar K] : (f.pushToR A).Linear K :=
  A.augment_linear.push f

end Geom

namespace CxSh

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Derived direct image over a square (base change). -/
@[implicit_reducible]
def Rpush (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.Rpush A).Arrow (g.Rpush B) :=
  u.god.push f g i h

variable {f : Geom S T} {g : Geom S' T'} {k : Geom S'' T''}
variable {i : Geom T' T} {j : Geom T'' T'}

lemma Rpush_base (u : A.Arrow B) (h) : (u.Rpush f g i h).base = i := rfl

lemma Rcounit_Rpush (u : A.Arrow B) (h) :
    (g.Rcounit B).comp (u.Rpush f g i h) = u.god.comp (f.Rcounit A) :=
  u.god.counit_push h

lemma Rpush_congr {u u' : A.Arrow B} {i' : Geom T' T}
    (hu : u = u') (hi : i = i') (h h') :
    u.Rpush f g i h = u'.Rpush f g i' h' := by subst_vars; rfl

@[simp] lemma Rpush_id (h) : (id A).Rpush f f (.id _) h = id _ :=
  (push_congr god_id rfl h h).trans (push_id (A := A.god) h)

lemma Rpush_comp (v : B.Arrow C) (u : A.Arrow B)
    (hv : j.comp k = g.comp v.base) (hu : i.comp g = f.comp u.base) :
    (v.Rpush g k j hv).comp (u.Rpush f g i hu) =
      (v.comp u).Rpush f k (i.comp j)
        (by rw [Geom.comp_assoc, hv, ← Geom.comp_assoc, hu, Geom.comp_assoc]; rfl) :=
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
    ((Geom.comp_id i).trans (Geom.id_comp i).symm) ?_
  rw [← comp_assoc, Geom.Rcounit_pushToR,
      comp_assoc, counit_push, ← comp_assoc, u.augment,
      comp_assoc, ← Geom.Rcounit_pushToR, ← comp_assoc, ← Rcounit_Rpush, comp_assoc]

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def Rpush (u : A.Hom B) (f : Geom S T) : (f.Rpush A).Hom (f.Rpush B) :=
  u.god.push f

lemma Rcounit_Rpush (u : A.Hom B) :
    (f.Rcounit B).comp (u.Rpush f).arrow = u.god.arrow.comp (f.Rcounit A) :=
  u.god.counit_push f

lemma arrow_Rpush (u : A.Hom B) :
    (u.Rpush f).arrow =
      u.arrow.Rpush f f (.id _) ((Geom.id_comp f).trans (Geom.comp_id f).symm) :=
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
  rw [Geom.pushToR, ← push_comp, u.augment]
  exact push_comp ..

end Hom

lemma push_smulMap (A : CxSh S) (f : Geom S T) [A.Scalar K] (r : K) :
    (A.smulMap r).push f = (f.pushCx A).smulMap r :=
  Hom.ext fun p => Cx.Hom.ext fun i x => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i x
    rfl

lemma Rpush_smulMap (A : CxSh S) (f : Geom S T) [A.Scalar K] (r : K) :
    (A.smulMap r).Rpush f = (f.Rpush A).smulMap r := by
  rw [Hom.Rpush, A.god_smulMap, push_smulMap]

end CxSh

namespace Geom

variable (f : Geom S T) (A : CxSh S)

/-! ### Global sections -/

def globalToPush :
    A.globalCx ⟶ₖ (f.pushCx A).globalCx :=
  (f.pushGlobalCx A).inverse (f.pushGlobalCx_bijective A)

@[simp] lemma pushGlobal_toPush :
    (f.pushGlobalCx A).comp (f.globalToPush A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.f_inverse_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

@[simp] lemma globalToPush_push :
    (f.globalToPush A).comp (f.pushGlobalCx A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.inverse_f_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

lemma linear_globalToPush [A.Scalar K] :
    (f.globalToPush A).Linear K :=
  (f.pushGlobalCx_linear A).inverse _

def leray :
    A.Rsections ⟶ₖ (f.Rpush A).Rsections :=
  (f.Rpush A).intoRsections.comp (f.globalToPush A.god)

lemma leray_comp_global :
    (f.leray A).comp (f.Rcounit A).global = (f.Rpush A).intoRsections := by
  change (f.leray A).comp (f.pushGlobalCx A.god) = _
  rw [leray, Cx.Hom.comp_assoc, globalToPush_push, Cx.Hom.comp_id]

lemma linear_leray [A.Scalar K] : (f.leray A).Linear K :=
  (f.Rpush A).intoRsections_linear.comp (f.linear_globalToPush A.god)

lemma rg_Rcounit_leray :
    (f.Rcounit A).rg.comp (f.leray A) = A.god.intoRsections := by
  rw [leray, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections, Cx.Hom.comp_assoc]
  rw [show (f.Rcounit A).global = f.pushGlobalCx A.god from rfl,
      pushGlobal_toPush, Cx.Hom.comp_id]

/-- Version over any object. -/
def lerayOn (U : Sh T) :
    A.cochains (f.pullSh U) ⟶ₖ (f.Rpush A).cochains U :=
  ((f.Rpush A).intoCochains U).comp (f.sectionsPush A.god U)

lemma linear_sectionsPush (U : Sh T) [A.Scalar K] :
    (f.sectionsPush A U).Linear K := by
  intro i r x
  apply (f.pushSection_bijective A U i).1
  rw [f.pushSection_linear (K := K), pushSection_sectionsPush, pushSection_sectionsPush]

lemma linear_lerayOn (U : Sh T) [A.Scalar K] : (f.lerayOn A U).Linear K :=
  ((f.Rpush A).intoCochains_linear U).comp (f.linear_sectionsPush A.god U)

end Geom

namespace CxSh

namespace Arrow

variable {S' : Site} {T' : Site} {A : CxSh S} {B : CxSh S'}
variable {f : Geom S T} {g : Geom S' T'} {i : Geom T' T}

lemma globalToPush (u : A.Arrow B) (h) :
    (u.push f g i h).global.comp (f.globalToPush A) =
      (g.globalToPush B).comp u.global := by
  calc
    _ = ((g.globalToPush B).comp (g.pushGlobalCx B)).comp _ := by
      rw [Geom.globalToPush_push, Cx.Hom.id_comp]
    _ = _ := by
      rw [Cx.Hom.comp_assoc, ← Cx.Hom.comp_assoc (g.pushGlobalCx B),
          push_global, Cx.Hom.comp_assoc, Geom.pushGlobal_toPush, Cx.Hom.comp_id]

lemma leray (u : A.Arrow B) (h) :
    (u.Rpush f g i h).rg.comp (f.leray A) =
      (g.leray B).comp u.rg := by
  rw [Geom.leray, Geom.leray, ← Cx.Hom.comp_assoc, ← intoRsections, Cx.Hom.comp_assoc]
  exact congrArg (fun k => (g.Rpush B).intoRsections.comp k)
    (u.god.globalToPush h)

end Arrow

lemma Hom.leray {A : CxSh S} {B : CxSh S} (u : A.Hom B) (f : Geom S T) :
    (u.Rpush f).rg.comp (f.leray A) = (f.leray B).comp u.rg := by
  rw [← Hom.rg_arrow, Hom.arrow_Rpush, Arrow.leray, Hom.rg_arrow]

end CxSh

namespace Geom

variable (f : Geom S T) (g : Geom T R)

/-! ### Ordinary adjunction and composition -/

def adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.pushCx A) :=
  (f.intoPush (.id _) u (h.trans (Geom.id_comp f).symm)).vertical rfl

lemma counit_adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.counitCx A).comp (f.adjoint u h).arrow = u := by
  rw [adjoint, CxSh.Arrow.arrow_vertical, counit_intoPush]

variable (A : CxSh S)

/-- First counit over g. -/
@[implicit_reducible]
def mid :
    ((g.comp f).pushCx A).Arrow (f.pushCx A) :=
  f.intoPush g ((g.comp f).counitCx A) rfl

lemma counit_mid :
    (f.counitCx A).comp (f.mid g A) = (g.comp f).counitCx A :=
  f.counit_intoPush ..

def composePush :
    ((g.comp f).pushCx A).Hom (g.pushCx (f.pushCx A)) :=
  g.adjoint (f.mid g A) rfl

def composePushInv :
    (g.pushCx (f.pushCx A)).Hom ((g.comp f).pushCx A) :=
  (g.comp f).adjoint ((f.counitCx A).comp (g.counitCx (f.pushCx A))) rfl

lemma counit_composePush :
    (g.counitCx (f.pushCx A)).comp (f.composePush g A).arrow = f.mid g A :=
  g.counit_adjoint ..

lemma counit_composePushInv :
    ((g.comp f).counitCx A).comp (f.composePushInv g A).arrow =
      (f.counitCx A).comp (g.counitCx (f.pushCx A)) :=
  (g.comp f).counit_adjoint ..

lemma composePushInv_comp :
    (f.composePushInv g A).comp (f.composePush g A) = .id _ := by
  refine CxSh.Hom.arrow_injective ?_
  refine (g.comp f).intoPush_ext rfl ?_
  rw [CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, counit_composePushInv,
      CxSh.Arrow.comp_assoc, counit_composePush, counit_mid]
  exact (CxSh.Arrow.comp_id _).symm

lemma composePush_comp_inv :
    (f.composePush g A).comp (f.composePushInv g A) = .id _ := by
  refine CxSh.Hom.arrow_injective ?_
  refine g.intoPush_ext rfl ?_
  rw [CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, counit_composePush]
  refine f.intoPush_ext rfl ?_
  rw [← CxSh.Arrow.comp_assoc, counit_mid, counit_composePushInv,
      ← CxSh.Arrow.comp_assoc]
  exact (CxSh.Arrow.comp_id _).symm

lemma linear_composePush [A.Scalar K] : (f.composePush g A).Linear K := by
  change (f.composePush g A).arrow.Semilinear (RingHom.id K)
  apply g.semilinear_of_counit
  rw [counit_composePush]
  apply f.semilinear_of_counit
  rw [counit_mid]
  exact ((g.comp f).counitCx_linear _).semi

/-- Derived composition comparison. -/
def composeR :
    ((g.comp f).Rpush A).Hom (g.Rpush (f.Rpush A)) :=
  (g.pushToR (f.Rpush A)).comp (f.composePush g A.god)

lemma Rcounit_composeR :
    (g.Rcounit (f.Rpush A)).comp (f.composeR g A).arrow =
      (f.Rpush A).augment.arrow.comp (f.mid g A.god) := by
  rw [composeR, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc,
      Rcounit_pushToR, CxSh.Arrow.comp_assoc, counit_composePush]

lemma linear_composeR [A.Scalar K] :
    (f.composeR g A).Linear K :=
  (g.linear_pushToR _).comp (f.linear_composePush g A.god)

end Geom

namespace CxSh.Arrow

variable {S' : Site} {T' : Site} {R' : Site}
variable {f : Geom S T} {f' : Geom S' T'}
variable {g : Geom T R} {g' : Geom T' R'}
variable {i : Geom T' T} {j : Geom R' R}
variable {A : CxSh S} {B : CxSh S'}

lemma paste (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    j.comp (g'.comp f') = (g.comp f).comp u.base := by
  rw [← Geom.comp_assoc, hl, Geom.comp_assoc, hu, Geom.comp_assoc]

lemma mid (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    (f'.mid g' B).comp (u.push _ _ _ (u.paste hu hl)) =
      (u.push f f' i hu).comp (f.mid g A) := by
  refine f'.intoPush_ext hl ?_
  rw [← comp_assoc, Geom.counit_mid, counit_push, ← comp_assoc,
      counit_push, comp_assoc, Geom.counit_mid]

lemma composePush (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    (f'.composePush g' B).arrow.comp (u.push _ _ _ (u.paste hu hl)) =
      ((u.push f f' i hu).push g g' j hl).comp (f.composePush g A).arrow := by
  refine g'.intoPush_ext ((Geom.comp_id j).trans (Geom.id_comp j).symm) ?_
  rw [← comp_assoc, Geom.counit_composePush, ← comp_assoc, counit_push,
      comp_assoc, Geom.counit_composePush]
  exact u.mid hu hl

lemma composeR (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    (f'.composeR g' B).arrow.comp (u.Rpush _ _ _ (u.paste hu hl)) =
      ((u.Rpush f f' i hu).Rpush g g' j hl).comp (f.composeR g A).arrow := by
  unfold Geom.composeR
  rw [Hom.comp_arrow, Hom.comp_arrow, comp_assoc]
  change (g'.pushToR _).arrow.comp
    ((f'.composePush g' B.god).arrow.comp (u.god.push _ _ _ (u.paste hu hl))) = _
  rw [u.god.composePush hu hl, ← comp_assoc, pushToR, comp_assoc]
  rfl

end CxSh.Arrow

namespace Geom

variable (f : Geom S T)

/-- A representative of the derived adjoint of an actual arrow. -/
def Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.Rpush A) :=
  (f.pushToR A).comp (f.adjoint u h)

lemma Rcounit_Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.Rcounit A).comp (f.Radjoint u h).arrow = A.augment.arrow.comp u := by
  rw [Radjoint, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, Rcounit_pushToR,
      CxSh.Arrow.comp_assoc, counit_adjoint]

lemma leray_Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    ((f.leray A).comp u.rg).comp B.intoRsections =
      (f.Radjoint u h).rg.comp B.intoRsections := by
  rw [Cx.Hom.comp_assoc, ← u.intoRsections, ← CxSh.Hom.rg_arrow,
      ← CxSh.Arrow.intoRsections, ← leray_comp_global,
      Cx.Hom.comp_assoc, ← CxSh.Arrow.global_comp, Rcounit_Radjoint,
      CxSh.Arrow.global_comp]
  rfl

variable (g : Geom T R) (A : CxSh S)

/-- Leray is compatible with vertical composition. -/
lemma leray_comp :
    (g.leray (f.Rpush A)).comp (f.leray A) =
      (f.composeR g A).rg.comp ((g.comp f).leray A) := by
  have e :
      (f.leray A).comp ((g.comp f).Rcounit A).global =
        (f.mid g A.god).rg.comp ((g.comp f).Rpush A).intoRsections := by
    rw [← CxSh.Arrow.intoRsections]
    change _ = (f.Rpush A).intoRsections.comp _
    rw [← leray_comp_global, Cx.Hom.comp_assoc, ← CxSh.Arrow.global_comp, counit_mid]
  have e' :
      ((g.leray (f.Rpush A)).comp (f.leray A)).comp ((g.comp f).Rcounit A).global =
        ((f.composeR g A).rg.comp ((g.comp f).leray A)).comp
          ((g.comp f).Rcounit A).global := by
    rw [Cx.Hom.comp_assoc, e, Cx.Hom.comp_assoc, leray_comp_global]
    exact g.leray_Radjoint (f.mid g A.god) rfl
  refine Cx.Hom.ext fun i x => ?_
  obtain ⟨y,rfl⟩ := ((g.comp f).pushGlobalCx_bijective A.god i).2 x
  exact Cx.Hom.congr_f e' y

end Geom
end OAI.NumberTheory.Transcendence
