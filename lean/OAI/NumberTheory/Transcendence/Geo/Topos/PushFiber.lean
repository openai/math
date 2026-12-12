module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import OAI.NumberTheory.Transcendence.Deep.Et.Gen

/-!
# From stalk to fiber

Restriction from the stalk of a pushforward (ordinary or derived) to sections
on a "fiber", more generally any space equipped with a continuous family of
generizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.id Geom.comp Sh.const

variable {X Y Z W : Site}

namespace Geom

@[implicit_reducible]
def constPt (X : Site) (p : Y.pt) : Geom X Y where
  pt _ := p
  over U := Sheets.const X (Y.ptOver U p)
  map i := Sheets.map_const X (Y.map i p)

theorem constPt_apply (X : Site) (p : Y.pt) (x : X.pt) : constPt X p x = p := rfl

theorem global_constPt (X : Site) (p : Y.pt) {A : Y.pt → Type*}
    (a : Sheets A) (v : A p) :
    ((constPt X p).pullSheets a).Global (fun _ => v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
  exact fun _ => (constPt X p).pull_good (Sheets.global_const X t _) hs

theorem pullSheets_constPt (X : Site) (p : Y.pt) {A : Y.pt → Type*}
    (a : Sheets A) :
    (constPt X p).pullSheets a = Sheets.const X (A p) :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const <| global_constPt X p a

theorem comp_constPt (X : Site) (p : Y.pt) (f : Geom Y Z) :
    f.comp (constPt X p) = constPt X (f p) :=
  Eq.symm (Geom.ext (fun _ => rfl) (fun U =>
    Sheets.map_from_const (global_constPt X p (f.over U))))

theorem constPt_comp (f : Geom X Y) (p : Z.pt) :
    (constPt Y p).comp f = constPt X p :=
  Eq.symm (Geom.ext (fun _ => rfl) (fun _ => Sheets.map_from_const (fun t =>
    f.pull_global (Sheets.global_const Y t))))

namespace Trans

variable {p : Y.pt} {f : Geom X Y}

theorem global (τ : (constPt X p).Trans f) {A : Y.pt → Type*} (a : Sheets A) (v : A p) :
    (f.pullSheets a).Global (fun x => (τ.app x).act a v) :=
  (τ.map_pull a).global (global_constPt X p a v)

def overPiece (g : Geom Z Y) (j : Geom X Z)
    (τ : (constPt X p).Trans (g.comp j))
    {U : Y.Obj} (t : Y.ptOver U p) :
    Sh.Piece j (g.overSh U) (Sh.const X Unit) := by
  exact Sh.Piece.ofMap ⟨fun x _ => (τ.app x).on t, Sheets.map_from_const (fun _ =>
    (τ.good U).global (Sheets.global_const X t))⟩

/-- Pre-whiskering with a constant-map source of the transformation. -/
def prePt (τ : (constPt X p).Trans f) (g : Geom Z X) :
    (constPt Z p).Trans (f.comp g) where
  app z := τ.app (g z)
  good U := Sheets.map_from_const (fun t =>
    g.pull_global ((τ.good U).global (Sheets.global_const X t)))

/-- Post-whiskering with a constant-map source of the transformation. -/
def postPt (τ : (constPt X p).Trans f) (g : Geom Y Z) :
    (constPt X (g p)).Trans (g.comp f) where
  app x := (τ.app x).push g
  good U := Sheets.map_from_const (fun t => τ.global (g.over U) t)

end Trans
end Geom

namespace CxSh.Arrow

open Geom (constPt)

section

variable {A : CxSh X} {B : CxSh Y} {C : CxSh Z}

def fromStalk (u : A.Arrow B) (p : X.pt)
    (τ : (constPt Y p).Trans u.base) :
    A.stalk p ⟶ₖ B.globalCx where
  f i :=
    { toFun := fun a => (B.sheets i).mkGlobal _
        ((u.map i).global (τ.global (A.sheets i) a))
      map_zero' := section_ext (A := B) (U := Sh.const Y Unit) (i := i) fun y _ =>
        map_zero (((u.app y).comp ((τ.app y).actCx A)).f i)
      map_add' := fun _ _ => section_ext (A := B) (U := Sh.const Y Unit) (i := i) fun y _ =>
        map_add (((u.app y).comp ((τ.app y).actCx A)).f i) _ _ }
  comm h a := section_ext fun y _ =>
    ((u.app y).comp ((τ.app y).actCx A)).comm h a

theorem fromStalk_eval (u : A.Arrow B) (p : X.pt)
    (τ : (constPt Y p).Trans u.base) (y : Y.pt) :
    (B.sectionEval _ y ()).comp (u.fromStalk p τ) =
      (u.app y).comp ((τ.app y).actCx A) := rfl

theorem fromStalk_global (u : A.Arrow B) (p : X.pt)
    (τ : (constPt Y p).Trans u.base) :
    (u.fromStalk p τ).comp (A.sectionEval _ p ()) = u.global := by
  refine Cx.Hom.ext fun i a => section_ext fun y _ => ?_
  exact congrArg ((u.app y).f i) ((τ.app y).act_global a.isGlobal)

theorem fromStalk_pre (u : A.Arrow B) (v : B.Arrow C) (q : Y.pt)
    (τ : (constPt Z q).Trans v.base) :
    (v.fromStalk q τ).comp (u.app q) =
      (v.comp u).fromStalk _ (τ.postPt u.base) := by
  refine Cx.Hom.ext fun i a => section_ext fun z _ => ?_
  exact congrArg ((v.app z).f i)
    (congrArg (fun d => d.f i a) ((τ.app z).actCx_arrow u))

theorem fromStalk_post (u : A.Arrow B) (v : B.Arrow C) (p : X.pt)
    (τ : (constPt Y p).Trans u.base) :
    v.global.comp (u.fromStalk p τ) =
      (v.comp u).fromStalk p (τ.prePt v.base) := rfl

theorem fromStalk_congr {u v : A.Arrow B} {p : X.pt}
    {τ : (constPt Y p).Trans u.base} {τ' : (constPt Y p).Trans v.base}
    (h : u = v) (e : τ.cast rfl (congrArg base h) = τ') :
    u.fromStalk p τ = v.fromStalk p τ' := by
  subst h; cases e; rfl

end

variable {A : CxSh X} {B : CxSh Z} {C : CxSh Y} {D : CxSh W}

/-- From the stalk of a pushforward, restrict to the fiber. -/
def pushFiber (u : A.Arrow B) (f : Geom X Y) (p : Y.pt)
    (τ : (constPt Z p).Trans (f.comp u.base)) :
    (f.pushCx A).stalk p ⟶ₖ B.globalCx :=
  (u.comp (f.counitCx A)).fromStalk p τ

section

variable (u : A.Arrow B) (f : Geom X Y) (p : Y.pt)
  (τ : (constPt Z p).Trans (f.comp u.base))

theorem pushFiber_eval (z : Z.pt) :
    (B.sectionEval _ z ()).comp (u.pushFiber f p τ) =
      (u.app z).comp (((f.counitCx A).app (u.base z)).comp
        ((τ.app z).actCx (f.pushCx A))) := rfl

theorem pushFiber_germ {U : Y.Obj} (t : Y.ptOver U p) :
    (u.pushFiber f p τ).comp (f.pushCxGerm A t) =
      u.onSection (τ.overPiece f u.base t) := by
  refine Cx.Hom.ext fun i s => section_ext fun z _ => ?_
  have e := (τ.app z).act_sec (f.pushSec (a := A.sheets i) (U := U) s) t
  exact congrArg ((u.app z).f i)
    ((congrArg (((f.counitCx A).app (u.base z)).f i) e).trans
      (congrArg (fun g => g.f i s) (f.counitCx_germ A (p := u.base z) ((τ.app z).on t))))

theorem pushFiber_global :
    (u.pushFiber f p τ).comp
      (((f.pushCx A).sectionEval _ p ()).comp (f.globalToPush A)) = u.global := by
  rw [pushFiber, ← Cx.Hom.comp_assoc, fromStalk_global, global_comp,
    Cx.Hom.comp_assoc]
  change Cx.Hom.comp _ ((f.pushGlobalCx A).comp _) = _
  simp

theorem pushFiber_post (v : B.Arrow D)
    (τ' : (constPt W p).Trans (f.comp (u.base.comp v.base)))
    (e : ∀ w, τ.app (v.base w) = τ'.app w) :
    v.global.comp (u.pushFiber f p τ) =
      (v.comp u).pushFiber f p τ' := by
  rw [pushFiber, fromStalk_post]
  refine fromStalk_congr (comp_assoc ..).symm (Geom.Trans.ext fun w => ?_)
  rw [Geom.Trans.cast_app]
  exact e w

theorem pushFiber_adjoint (v : C.Arrow A) (h : v.base = f)
    (τ' : (constPt Z p).Trans (v.base.comp u.base))
    (e : τ.cast rfl (by rw [h]) = τ') :
    (u.pushFiber f p τ).comp ((f.adjoint v h).app p) =
      (u.comp v).fromStalk p τ' := by
  subst f
  subst τ'
  refine (fromStalk_pre (v.base.adjoint v rfl).arrow (u.comp (v.base.counitCx A)) p τ).trans ?_
  refine fromStalk_congr ?_ ?_
  · rw [comp_assoc, Geom.counit_adjoint]
  · refine Geom.Trans.ext fun z => ?_
    rw [Geom.Trans.cast_app, Geom.Trans.cast_app]
    exact (τ.app z).push_id

end

section
variable {J : Site} {E : CxSh W}

theorem pushFiber_push (u : A.Arrow B) (v : E.Arrow A)
    (f : Geom X Y) (g : Geom W J) (i : Geom Y J)
    (h : i.comp f = g.comp v.base) (p : Y.pt)
    (τ : (constPt Z p).Trans (f.comp u.base))
    (τ' : (constPt Z (i p)).Trans (g.comp (v.base.comp u.base)))
    (e : (τ.postPt i).cast rfl (by rw [← Geom.comp_assoc, h, Geom.comp_assoc]) = τ') :
    (u.pushFiber f p τ).comp ((v.push g f i h).app p) =
      (u.comp v).pushFiber g (i p) τ' := by
  rw [pushFiber, fromStalk_pre, pushFiber]
  refine fromStalk_congr ?_ e
  rw [comp_assoc, counit_push, comp_assoc]

end

/-- From the stalk of a derived pushforward, restrict to the fiber. -/
def RpushFiber (u : A.Arrow B) (f : Geom X Y) (p : Y.pt)
    (τ : (constPt Z p).Trans (f.comp u.base)) :
    (f.Rpush A).stalk p ⟶ₖ B.Rsections :=
  u.god.pushFiber f p τ

theorem pushFiber_congr {u v : A.Arrow B} {f : Geom X Y} {p : Y.pt}
    {τ : (constPt Z p).Trans (f.comp u.base)}
    {τ' : (constPt Z p).Trans (f.comp v.base)}
    (h : u = v) (e : τ.cast rfl (by rw [h]) = τ') :
    u.pushFiber f p τ = v.pushFiber f p τ' := by subst v τ'; rfl

section

variable (u : A.Arrow B) (f : Geom X Y) (p : Y.pt)
  (τ : (constPt Z p).Trans (f.comp u.base))

theorem RpushFiber_eval (z : Z.pt) :
    (B.god.sectionEval _ z ()).comp (u.RpushFiber f p τ) =
      (u.god.app z).comp (((f.Rcounit A).app (u.base z)).comp
        ((τ.app z).actCx (f.Rpush A))) := rfl

theorem RpushFiber_germ {U : Y.Obj} (t : Y.ptOver U p) :
    (u.RpushFiber f p τ).comp (f.pushCxGerm A.god t) =
      u.onCochains (τ.overPiece f u.base t) :=
  u.god.pushFiber_germ f p τ t

theorem RpushFiber_global :
    (u.RpushFiber f p τ).comp
      (((f.Rpush A).sectionEval _ p ()).comp (f.globalToPush A.god)) = u.rg :=
  u.god.pushFiber_global f p τ

theorem RpushFiber_post (v : B.Arrow D)
    (τ' : (constPt W p).Trans (f.comp (u.base.comp v.base)))
    (e : ∀ w, τ.app (v.base w) = τ'.app w) :
    v.rg.comp (u.RpushFiber f p τ) =
      (v.comp u).RpushFiber f p τ' := by
  refine (u.god.pushFiber_post f p τ v.god τ' e).trans ?_
  exact pushFiber_congr (god_comp v u).symm rfl

theorem RpushFiber_pushToR :
    (u.RpushFiber f p τ).comp ((f.pushToR A).app p) =
      B.intoRsections.comp (u.pushFiber f p τ) := by
  change (fromStalk (u.god.comp (f.Rcounit A)) p τ).comp ((f.pushToR A).arrow.app p) =
    B.augment.arrow.global.comp (u.pushFiber f p τ)
  rw [pushFiber, fromStalk_pre, fromStalk_post]
  refine fromStalk_congr ?_ (Geom.Trans.ext fun z => ?_)
  · rw [comp_assoc, Geom.Rcounit_pushToR, ← comp_assoc, ← augment, comp_assoc]
  · rw [Geom.Trans.cast_app]
    exact (τ.app z).push_id

theorem RpushFiber_Radjoint (v : C.Arrow A) (h : v.base = f)
    (τ' : (constPt Z p).Trans (v.base.comp u.base))
    (e : τ.cast rfl (by rw [h]) = τ') :
    (u.RpushFiber f p τ).comp ((f.Radjoint v h).app p) =
      B.intoRsections.comp ((u.comp v).fromStalk p τ') := by
  rw [Geom.Radjoint]
  change Cx.Hom.comp _ (((f.pushToR A).app p).comp ((f.adjoint v h).app p)) = _
  rw [← Cx.Hom.comp_assoc, RpushFiber_pushToR, Cx.Hom.comp_assoc,
    pushFiber_adjoint u f p τ v h τ' e]

end

theorem RpushFiber_Rpush {J : Site} (u : A.Arrow B) (v : D.Arrow A)
    (f : Geom X Y) (g : Geom W J) (i : Geom Y J)
    (h : i.comp f = g.comp v.base) (p : Y.pt)
    (τ : (constPt Z p).Trans (f.comp u.base))
    (τ' : (constPt Z (i p)).Trans (g.comp (v.base.comp u.base)))
    (e : (τ.postPt i).cast rfl (by rw [← Geom.comp_assoc, h, Geom.comp_assoc]) = τ') :
    (u.RpushFiber f p τ).comp ((v.Rpush g f i h).app p) =
      (u.comp v).RpushFiber g (i p) τ' := by
  refine (u.god.pushFiber_push v.god f g i h p τ τ' e).trans ?_
  exact pushFiber_congr (god_comp u v).symm rfl

theorem RpushFiber_congr {u v : A.Arrow B} {f : Geom X Y} {p : Y.pt}
    {τ : (constPt Z p).Trans (f.comp u.base)}
    {τ' : (constPt Z p).Trans (f.comp v.base)}
    (h : u = v) (e : τ.cast rfl (by rw [h]) = τ') :
    u.RpushFiber f p τ = v.RpushFiber f p τ' := by subst v τ'; rfl

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
