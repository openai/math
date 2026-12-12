module

public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Push
public import OAI.NumberTheory.Transcendence.ToposInterop.ChartMaps
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# Comparing ringed geometric morphisms and direct/inverse images

For `f : Geom X Y` with `φ : RingSh.Map f S R` (a morphism of ringed
(pointed) topoi) we have an adjunction between modules.
The `RingSh.Map` datum is equivalently the usual morphism into the
direct image ring.

If `f` is presented by a functor on chart categories (`Geom.Models`),
we have a corresponding morphism of Mathlib sheaves of rings
(`RingSh.Realization.Compatible`, `mapHom`; bijective correspondence
in a stable universe range). We identify pushforward and pullback of
modules with Mathlib's, compatibly with adjunction (`pushIso`, `pullIso`).
In particular:

* For a `ModSh.Map`, we have `pushArrow` the corresponding Mathlib
  module morphism to the pushforward; it is defined by the formula
  on sections one expects from the given stalk maps.
  This correspondence is bijective.
* We also have `pullArrow`, the adjoint Mathlib morphism.
* `IsPush` iff `pushArrow` an iso; `IsBC` iff `pullArrow` an iso.

The comparison results have natural stable universe constraints; when
working across several site/coefficients universes, the precise levels
may need to be given explicitly. `pullIso` etc take a right-adjointness
instance as required by the statement (Mathlib's pullback construction);
this is available by `Compatible.isRightAdjoint`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
open scoped RingSh.Realization

universe x y z a b v w

variable {X : Site.{x}} {Y : Site.{y}} {f : Geom X Y}
variable {R : RingSh.{x, a} X} {S : RingSh.{y, b} Y}

namespace RingSh.Map

def precomp (φ : RingSh.Map f S R) {T : RingSh Y} (τ : T.Hom S) : RingSh.Map f T R where
  stalk p := (φ p).comp (τ (f p))
  good _ _ h := φ.good (f.pull_map τ.good h)

/-- The usual description as a morphism of rings into the direct image. -/
def equivHomPush (f : Geom X Y) (S : RingSh Y) (R : RingSh X) :
    RingSh.Map f S R ≃ S.Hom (f.pushRing R) where
  toFun := transpose
  invFun := (f.counitRing R).precomp
  left_inv ψ := by ext; exact ψ.counitRing_transpose ..
  right_inv τ := (f.isPush_counitRing R).ext_hom
    (((f.counitRing R).precomp τ).counitRing_transpose)

variable (φ : RingSh.Map f S R)

@[implicit_reducible]
def pushFunctor : ModSh.{x, a, v} R ⥤ ModSh.{y, b, max x y v} S where
  obj := φ.pushMod
  map := φ.pushHom
  map_id := φ.pushHom_id
  map_comp u v := φ.pushHom_comp v u

@[implicit_reducible]
def pullFunctor : ModSh.{y, b, v} S ⥤ ModSh.{x, a, max a v} R where
  obj := φ.pullMod
  map := φ.pullHom
  map_id := φ.pullHom_id
  map_comp u v := φ.pullHom_comp v u

def pullPushHom (N : ModSh S) (M : ModSh R) :
    (φ.pullMod N).Hom M ≃ N.Hom (φ.pushMod M) :=
  ((φ.isBC_unitMod N).homEquiv M).trans ((φ.isPush_counitMod M).homEquiv N).symm

variable {N N' : ModSh S} {M M' : ModSh R}

lemma counitMod_pullPushHom (u : (φ.pullMod N).Hom M) (p : X.pt) (z : N (f p)) :
    φ.counitMod M p (φ.pullPushHom N M u (f p) z) = u p (φ.unitMod N p z) :=
  ((φ.unitMod N).postcomp u).counitMod_transpose p z

lemma pullPushHom_symm_unitMod (u : N.Hom (φ.pushMod M)) (p : X.pt) (z : N (f p)) :
    (φ.pullPushHom N M).symm u p (φ.unitMod N p z) = φ.counitMod M p (u (f p) z) :=
  ((φ.counitMod M).precomp u).fromPull_unitMod p z

lemma pullPushHom_comp_right (u : (φ.pullMod N).Hom M) (v : M.Hom M') :
    φ.pullPushHom N M' (v.comp u) = (φ.pushHom v).comp (φ.pullPushHom N M u) :=
  (φ.isPush_counitMod M').ext_hom (by simp [counitMod_pullPushHom, counitMod_pushHom])

lemma pullPushHom_symm_comp (u : N'.Hom N) (v : N.Hom (φ.pushMod M)) :
    (φ.pullPushHom N' M).symm (v.comp u) = ((φ.pullPushHom N M).symm v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N').ext_hom (by simp [pullPushHom_symm_unitMod, pullHom_unitMod])

/-- The adjunction for a morphism of ringed (pointed) toposes. -/
def modAdjunction :
    (φ.pullFunctor : ModSh.{y, b, max x y a v} S ⥤ _) ⊣ φ.pushFunctor :=
  Adjunction.mkOfHomEquiv {
    homEquiv := φ.pullPushHom
    homEquiv_naturality_left_symm := φ.pullPushHom_symm_comp
    homEquiv_naturality_right := φ.pullPushHom_comp_right }

lemma modAdjunction_homEquiv (N : ModSh.{y, b, max x y a v} S) (M : ModSh R) :
    (modAdjunction.{x, y, a, b, v} φ).homEquiv N M = φ.pullPushHom N M :=
  by rw [modAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

lemma pullPushHom_fromPull (u : ModSh.Map φ N M) :
    φ.pullPushHom N M u.fromPull = u.transpose :=
  (φ.isPush_counitMod M).ext_hom
    (by simp [counitMod_pullPushHom, u.fromPull_unitMod, u.counitMod_transpose])

end RingSh.Map

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

def evalRing (m : f.Models F) (U : Y.Obj) :
    (f.pushRing R).Sec U ≃+* R.Sec (F.obj U) :=
  RingEquiv.ofBijective ((f.counitRing R).sec (m.sec U)) (m.bijective_eval U)

/-- Direct image as a sheaf of rings agrees. -/
def push (k : Y.topology = K) : Realization (f.pushRing R)
    ((F.sheafPushforwardContinuous RingCat K J).obj R') where
  topology_eq := k
  app U := (e.app (F.obj U)).trans (evalRing m U).symm
  naturality {U V} i r := by
    apply (evalRing m V).injective
    change R'.obj.obj (op (F.obj U)) at r
    have nat (s : (f.pushRing R).Sec U) :
        evalRing m V (s.res i) = (evalRing m U s).res (F.map i) :=
      m.eval_res i s
    change evalRing m V ((evalRing m V).symm (e.app _ (R'.obj.map (F.map i).op r))) =
      evalRing m V (((evalRing m U).symm (e.app _ r)).res i)
    rw [nat, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, e.naturality]

def hom (e : Realization R R') {T : RingSh X} {T' : Sheaf J RingCat.{z}}
    (d : Realization T T') (g : R.Hom T) : R' ⟶ T' :=
  ⟨{ app U := RingCat.ofHom <| (d.app U.unop).symm.toRingHom.comp
       ((g.sec U.unop).comp (e.app U.unop).toRingHom)
     naturality {U V} i := by
       refine ConcreteCategory.hom_ext _ _ (fun r => (d.app V.unop).injective ?_)
       change d.app V.unop ((d.app _).symm (g.sec _ (e.app _ (R'.obj.map i.unop.op r)))) =
         d.app _ (T'.obj.map i.unop.op ((d.app U.unop).symm (g.sec _ (e.app _ r))))
       rw [e.naturality, d.naturality, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
       rfl }⟩

lemma app_hom (e : Realization R R') {T : RingSh X} {T' : Sheaf J RingCat.{z}}
    (d : Realization T T') (g : R.Hom T) (U : X.Obj) (r : R'.obj.obj (op U)) :
    d.app U ((e.hom d g).hom.app (op U) r) = g.sec U (e.app U r) :=
  (d.app U).apply_symm_apply _

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-- The ringed site map represents the given concrete ring map. -/
def Compatible : Prop :=
  ∀ (U : Y.Obj) (s : S'.obj.obj (op U)),
    e.app (F.obj U) (φ'.hom.app (op U) s) = φ.sec (m.sec U) (d.app U s)

/-- The Mathlib morphism induced by a concrete morphism. -/
def mapHom : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R' :=
  d.hom (e.push m d.topology_eq) φ.transpose

lemma compatible_mapHom : Compatible e d m φ (mapHom e d m φ) := by
  intro U s
  let v : R'.obj.obj (op (F.obj U)) := (mapHom e d m φ).hom.app (op U) s
  have h : (evalRing m U).symm (e.app _ v) = φ.transpose.sec _ (d.app _ s) :=
    d.app_hom (e.push m d.topology_eq) φ.transpose U s
  change e.app _ v = _
  rw [← (evalRing m U).apply_symm_apply (e.app _ v), h]
  ext
  exact φ.counitRing_transpose ..

lemma compatible_iff :
    Compatible e d m φ φ' ↔ φ' = mapHom e d m φ := by
  constructor
  · intro h
    ext U s
    exact (e.app _).injective ((h _ s).trans ((compatible_mapHom e d m φ) _ s).symm)
  · rintro rfl; exact compatible_mapHom e d m φ

lemma bijective_hom {R T : RingSh.{x, a} X} {R' T' : Sheaf J RingCat.{max x a}}
    (e : Realization R R') (d : Realization T T') :
    Function.Bijective (e.hom d) := by
  let ff := Functor.FullyFaithful.ofFullyFaithful
    (ringFunctor.{x, a} e.topology_eq ⋙ sheafCompose J (forget₂ CommRingCat RingCat))
  exact ((ff.homEquiv (X := R) (Y := T)).trans
    (e.ringIso.symm.homCongr d.ringIso.symm)).bijective

lemma bijective_mapHom {S : RingSh.{y, max x y a} Y}
    {R' : Sheaf J RingCat.{max x y a}} {S' : Sheaf K RingCat.{max x y a}}
    (e : Realization R R') (d : Realization S S') (m : f.Models F) :
    Function.Bijective (mapHom e d m) :=
  (d.bijective_hom (e.push m d.topology_eq)).comp (Map.equivHomPush f S R).bijective

/-! ## Pushforward and pullback of modules -/

variable {e d m φ φ'}

namespace Compatible

variable (h : Compatible e d m φ φ')
variable {N : ModSh.{y, b, max x y w} S} {M : ModSh.{x, a, max x y w} R}

def pushArrow (u : ModSh.Map φ N M) :
    d.modFunctor.obj N ⟶ (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  homMk (fun U => (u.sec (m.sec U)).toAddMonoidHom)
    (by
      intro U V i s
      change N.Sec U at s
      change u.sec _ (s.res i) = (u.sec _ s).res (F.map i)
      ext
      simp only [Sheets.Hom.res_app, ModSh.Map.sec_apply, m.natural])
    (by
      intro U r s
      change N.Sec U at s
      change u.sec (m.sec U) (d.app U r • s) =
        e.app _ (φ'.hom.app (op U) r) • u.sec (m.sec U) s
      rw [LinearMap.map_smulₛₗ, h U r])

lemma pushArrow_sec (u : ModSh.Map φ N M) (U : Y.Obj)
    (s : (d.modFunctor.obj N).val.obj (op U)) :
    e.modSec M (F.obj U) ((pushArrow.{x, y, z, a, b, w} h u).val.app (op U) s) =
      u.sec (m.sec U) (d.modSec N U s) := rfl

def pushIsoApp (M : ModSh.{x, a, max x y w} R) :
    d.modFunctor.obj (φ.pushMod M) ≅
      (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  let v := pushArrow.{x, y, z, a, b, w} h (φ.counitMod M)
  have : IsIso v := (isIso_iff_bijective v).mpr (fun U => m.bijective_eval (a := M.sheets) U)
  asIso v

/-- Pushforward comparison. -/
def pushIso :
    (φ.pushFunctor : ModSh.{x, a, max x y w} R ⥤ _) ⋙ d.modFunctor ≅
      e.modFunctor ⋙ SheafOfModules.pushforward φ' :=
  NatIso.ofComponents (pushIsoApp.{x, y, z, a, b, w} h) (by
    intro M M' v
    ext U s
    exact Sheets.Hom.ext <| funext fun p => funext fun i =>
      φ.counitMod_pushHom v p ((show (φ.pushMod M).Sec U.unop from s)
        (f p) (m.sec _ p i)))

lemma pushArrow_eq (u : ModSh.Map φ N M) :
    pushArrow.{x, y, z, a, b, w} h u =
      d.modFunctor.map u.transpose ≫ (pushIsoApp.{x, y, z, a, b, w} h M).hom := by
  ext U s
  exact Sheets.Hom.ext <| funext fun p => funext fun i =>
    (u.counitMod_transpose p ((show N.Sec U.unop from s) (f p) (m.sec _ p i))).symm

lemma bijective_pushArrow :
    Function.Bijective (pushArrow.{x, y, z, a, b, w} h : ModSh.Map φ N M → _) := by
  rw [show pushArrow.{x, y, z, a, b, w} h = _ from funext (pushArrow_eq.{x, y, z, a, b, w} h)]
  exact ((pushIsoApp.{x, y, z, a, b, w} h M).homToEquiv.bijective).comp
    ((Functor.FullyFaithful.ofFullyFaithful d.modFunctor).homEquiv.bijective.comp
      ((φ.isPush_counitMod M).homEquiv N).symm.bijective)

lemma isIso_pushArrow (u : ModSh.Map φ N M) :
    IsIso (pushArrow.{x, y, z, a, b, w} h u) ↔ u.IsPush := by
  rw [pushArrow_eq.{x, y, z, a, b, w}, isIso_comp_right_iff, isIso_iff_of_reflects_iso,
      u.isPush_iff_bijective_transpose]
  exact ModSh.isIso_iff_bijective _

include h in
lemma isRightAdjoint : (SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint :=
  ToposInterop.rightAdjointAcross
    (Map.modAdjunction.{x, y, a, b, w} φ)
    (modEquivalence.{y, max x a w} d)
    (modEquivalence.{x, max y a w} e)
    (pushIso.{x, y, z, a, b, max a w} h)

variable [(SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint]
variable {N : ModSh.{y, b, max x y a w} S} {M : ModSh.{x, a, max x y a w} R}

/-- Pullback comparison (the mate of pushforward comparison). -/
def pullIso :
    (d.modFunctor : ModSh.{y, b, max x y a w} S ⥤ _) ⋙ SheafOfModules.pullback φ' ≅
      φ.pullFunctor ⋙ e.modFunctor :=
  have : (e.modFunctor : ModSh.{x, a, max x y a w} R ⥤ _).IsEquivalence :=
    (modEquivalence.{x, max y a w} e).isEquivalence_functor
  ToposInterop.leftAdjointComparison (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)

def pullArrow (u : ModSh.Map φ N M) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ⟶ e.modFunctor.obj M :=
  ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).symm
    (pushArrow.{x, y, z, a, b, max a w} h u)

def pullIsoApp (N : ModSh.{y, b, max x y a w} S) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ≅ e.modFunctor.obj (φ.pullMod N) :=
  (pullIso.{x, y, z, a, b, w} h).app N

lemma pullArrow_eq (u : ModSh.Map φ N M) :
    pullArrow.{x, y, z, a, b, w} h u =
      (pullIsoApp.{x, y, z, a, b, w} h N).hom ≫ e.modFunctor.map u.fromPull := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).injective
  rw [pullArrow, _root_.Equiv.apply_symm_apply]
  have eq := ToposInterop.leftAdjointMap_adj (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)
    (X := N) (Y := M) u.fromPull
  have eh : ((Map.modAdjunction.{x, y, a, b, w} φ).homEquiv N M) u.fromPull = u.transpose := by
    rw [Map.modAdjunction_homEquiv.{x, y, a, b, w}]
    exact φ.pullPushHom_fromPull u
  rw [eh] at eq
  rw [pushArrow_eq.{x, y, z, a, b, max a w}]
  exact eq.symm

lemma isIso_pullArrow (u : ModSh.Map φ N M) :
    IsIso (pullArrow.{x, y, z, a, b, w} h u) ↔ u.IsBC := by
  rw [pullArrow_eq.{x, y, z, a, b, w}, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
      u.isBC_iff_bijective_fromPull]
  exact ModSh.isIso_iff_bijective _

end Compatible

end RingSh.Realization

end OAI.NumberTheory.Transcendence
