module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic

/-!
# Generization in point-presented sites

For chosen points `x`, `y` of a site `S`, a generization `g : S.Gen x y`
assigns to each chart-element at `x` one at `y`, naturally in the chart.
It acts on any sheaf by a map of stalks `g.act`, characterized by the
fact that it preserves sections (`g.act_good`).

A geometric map `f` pushes generizations (`g.push f`), compatibly with
the action on stalks of pulled sheaves.

A transformation `τ : Geom.Trans f f'` between geometric maps is a
family of generizations `τ.app x`, varying continuously in the sense that
on each chart (hence each sheaf) they provide a map of pulled-back
sheaves. Its naturality with respect to generizations follows.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

structure Site.Gen (S : Site) (x y : S.pt) where
  on {U : S.Obj} : S.ptOver U x → S.ptOver U y
  nat {U V : S.Obj} (i : U ⟶ V) (t : S.ptOver U x) :
    on (S.map i x t) = S.map i y (on t)

variable {S T R : Site}

namespace Site.Gen

variable {w x y z : S.pt} {U V : S.Obj}
variable {A B C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}

@[ext] lemma ext {g h : S.Gen x y}
    (e : ∀ (U : S.Obj) (t : S.ptOver U x), g.on t = h.on t) : g = h := by
  cases g
  cases h
  congr
  exact funext fun _ => funext (e _)

def id (x : S.pt) : S.Gen x x :=
  ⟨fun t => t, fun _ _ => rfl⟩

@[simp] lemma id_on (t : S.ptOver U x) : (id x).on t = t := rfl

def comp (h : S.Gen y z) (g : S.Gen x y) : S.Gen x z where
  on t := h.on (g.on t)
  nat _ _ := by rw [g.nat, h.nat]

@[simp] lemma comp_on (h : S.Gen y z) (g : S.Gen x y) (t : S.ptOver U x) :
    (h.comp g).on t = h.on (g.on t) := rfl

variable (g : S.Gen x y)

@[simp] lemma id_comp : (id y).comp g = g := rfl
@[simp] lemma comp_id : g.comp (id x) = g := rfl
lemma comp_assoc (k : S.Gen y z) (h : S.Gen x y) (g : S.Gen w x) :
    (k.comp h).comp g = k.comp (h.comp g) := rfl

def ofEq (e : x = y) : S.Gen x y := e ▸ id x

@[simp] lemma ofEq_rfl : ofEq (x := x) rfl = id x := rfl

lemma ofEq_on (e : x = y) (t : S.ptOver U x) : (ofEq e).on t = e ▸ t := by cases e; rfl

lemma preserve {s : S.Fam A U} {r : S.Fam A V} (hs : a.Good s) (hr : a.Good r)
    (t : S.ptOver U x) (u : S.ptOver V x) (h : s x t = r x u) :
    s y (g.on t) = r y (g.on u) := by
  obtain ⟨W, v, i, j, rfl, rfl⟩ := S.refine_pair t u
  obtain ⟨D, d, k, rfl, e⟩ := a.local_eq (hs.res i) (hr.res j) v h
  rw [g.nat, g.nat k, g.nat j, g.nat k]
  exact e y _

lemma act_exists (a : Sheets A) :
    ∃ f : A x → A y, ∀ (U : S.Obj) (s : S.Fam A U), a.Good s → ∀ t, f (s x t) = s y (g.on t) := by
  choose V u r hr e using fun v : A x => a.exists_good v
  exact ⟨fun v => r v y (g.on (u v)), fun _ _ hs _ => g.preserve (hr _) hs _ _ (e _)⟩

/-- Action on stalks of sheaves, characterized by `act_good`. -/
def act (a : Sheets A) : A x → A y := (g.act_exists a).choose

lemma act_good {s : S.Fam A U} (hs : a.Good s) (t : S.ptOver U x) :
    g.act a (s x t) = s y (g.on t) :=
  (g.act_exists a).choose_spec U s hs t

lemma act_sec (s : a.Sec U) (t : S.ptOver U x) :
    g.act a (s x t) = s y (g.on t) := g.act_good s.good t

lemma act_global {s : ∀ p, A p} (hs : a.Global s) :
    g.act a (s x) = s y := by
  obtain ⟨U, ⟨t⟩⟩ := S.inhabited x
  exact g.act_good (hs U) t

lemma act_map {f : ∀ p, A p → B p} (hf : a.Map b f) (v : A x) :
    g.act b (f x v) = f y (g.act a v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
  rw [g.act_good hs]
  exact g.act_good (hf hs) t

lemma act_nat (f : a.Hom b) (v : A x) :
    g.act b (f x v) = f y (g.act a v) := g.act_map f.map v

lemma act_map₂ {f : ∀ p, A p → B p → C p} (hf : a.Map₂ b c f)
    (u : A x) (v : B x) :
    g.act c (f x u v) = f y (g.act a u) (g.act b v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good u
  obtain ⟨V, t', i, rfl, r, hr, rfl⟩ := b.exists_good_over t v
  rw [g.act_good hs, g.nat, g.act_good hr]
  exact g.act_good (hf (hs.res i) hr) t'

@[simp] lemma act_chart (t : S.ptOver U x) :
    g.act (S.chart U) t = g.on t :=
  g.act_good (S.chart_good_id U) t

@[simp] lemma act_const {K : Type*} (k : K) : g.act (Sheets.const S K) k = k :=
  g.act_global (Sheets.global_const S k)

@[simp] lemma id_act (a : Sheets A) (v : A x) : (id x).act a v = v := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
  exact (id x).act_good hs t

lemma comp_act (h : S.Gen y z) (g : S.Gen x y) (a : Sheets A) (v : A x) :
    (h.comp g).act a v = h.act a (g.act a v) := by
  obtain ⟨U, t, s, hs, rfl⟩ := a.exists_good v
  rw [act_good _ hs, act_good _ hs, act_good _ hs, comp_on]

lemma ofEq_act (e : x = y) (a : Sheets A) (v : A x) :
    (ofEq e).act a v = e ▸ v := by cases e; simp

/-- Push a generization along a geometric map. -/
def push (f : Geom S T) : T.Gen (f x) (f y) where
  on {U} := g.act (f.over U)
  nat i t := g.act_map (f.map i) t

lemma push_on (f : Geom S T) {D : T.Obj} (t : T.ptOver D (f x)) :
    (g.push f).on t = g.act (f.over D) t := rfl

lemma push_act (f : Geom S T) {D : T.pt → Type*} (d : Sheets D) (v : D (f x)) :
    (g.push f).act d v = g.act (f.pullSheets d) v := by
  obtain ⟨V, t, s, hs, rfl⟩ := d.exists_good v
  rw [act_good _ hs, push_on]
  exact (g.act_nat (f.pullSec (d.mkSec s hs)) t).symm

@[simp] lemma id_push (x : S.pt) (f : Geom S T) : (id x).push f = id (f x) :=
  ext fun U t => id_act (f.over U) t

lemma comp_push (h : S.Gen y z) (g : S.Gen x y) (f : Geom S T) :
    (h.comp g).push f = (h.push f).comp (g.push f) :=
  ext fun U t => comp_act h g (f.over U) t

@[simp] lemma ofEq_push (e : x = y) (f : Geom S T) :
    (ofEq e).push f = ofEq (congrArg f e) := by cases e; simp

lemma push_id : g.push (.id S) = g :=
  ext fun _ _ => act_chart ..

lemma push_comp (f : Geom S T) (k : Geom T R) :
    g.push (k.comp f) = (g.push f).push k :=
  ext fun U t => (g.push_act f (k.over U) t).symm

/-- Invertible generization. -/
def IsIso : Prop := ∀ U : S.Obj, Function.Bijective (@g.on U)

lemma isIso_of_inv (h : S.Gen y x) (e : h.comp g = id x) (e' : g.comp h = id y) :
    g.IsIso := by
  intro U
  exact ⟨Function.LeftInverse.injective (g := h.on) (fun t => by rw [← comp_on, e]; rfl),
    fun t => ⟨h.on t, by rw [← comp_on, e']; rfl⟩⟩

lemma isIso_id (x : S.pt) : (id x).IsIso := fun _ => Function.bijective_id

lemma isIso_ofEq (e : x = y) : (ofEq e).IsIso := by cases e; exact isIso_id _

variable {g}

lemma IsIso.comp {h : S.Gen y z} (hh : h.IsIso) (hg : g.IsIso) :
    (h.comp g).IsIso := fun U => (hh U).comp (hg U)

def IsIso.inv (hg : g.IsIso) : S.Gen y x where
  on {U} := (Equiv.ofBijective _ (hg U)).symm
  nat {U V} i t := (Equiv.ofBijective _ (hg V)).injective (by
    rw [Equiv.apply_symm_apply]
    conv_rhs => rw [Equiv.ofBijective_apply, g.nat]
    exact congrArg _ ((Equiv.ofBijective _ (hg U)).apply_symm_apply _).symm)

@[simp] lemma IsIso.inv_comp (hg : g.IsIso) : hg.inv.comp g = id x :=
  ext fun U t => (Equiv.ofBijective _ (hg U)).symm_apply_apply t

@[simp] lemma IsIso.comp_inv (hg : g.IsIso) : g.comp hg.inv = id y :=
  ext fun U t => (Equiv.ofBijective _ (hg U)).apply_symm_apply t

lemma IsIso.iso_inv (hg : g.IsIso) : hg.inv.IsIso :=
  isIso_of_inv _ g hg.comp_inv hg.inv_comp

lemma IsIso.act_bijective (hg : g.IsIso) (a : Sheets A) :
    Function.Bijective (g.act a) :=
  ⟨Function.LeftInverse.injective (g := hg.inv.act a)
    (fun _ => by rw [← comp_act, hg.inv_comp, id_act]),
    fun v => ⟨hg.inv.act a v, by rw [← comp_act, hg.comp_inv, id_act]⟩⟩

lemma IsIso.push (hg : g.IsIso) (f : Geom S T) : (g.push f).IsIso :=
  fun U => hg.act_bijective (f.over U)

variable (g)

abbrev actAdd [∀ p, AddCommGroup (A p)] (a : Sheets A) [ha : a.Additive] :
    A x →+ A y where
  toFun := g.act a
  map_zero' := g.act_global ha.zero
  map_add' := g.act_map₂ ha.add

lemma actAdd_apply [∀ p, AddCommGroup (A p)] (a : Sheets A) [a.Additive] (v : A x) :
    g.actAdd a v = g.act a v := rfl

abbrev actRing (K : RingSh S) : K x →+* K y where
  __ := g.actAdd K.sheets
  map_one' := g.act_global (a := K.sheets) (s := 1) (fun _ => K.good_one)
  map_mul' := g.act_map₂ (a := K.sheets) (b := K.sheets) (c := K.sheets)
    (f := fun _ => (· * ·)) (fun _ _ _ => K.good_mul)

lemma actRing_apply (K : RingSh S) (v : K x) : g.actRing K v = g.act K.sheets v := rfl

abbrev actMod {K : RingSh S} (M : ModSh K) : M x →ₛₗ[g.actRing K] M y where
  __ := g.actAdd M.sheets
  map_smul' := g.act_map₂ (a := K.sheets) (b := M.sheets) (c := M.sheets)
    (f := fun _ => (· • ·)) (fun _ _ _ => M.good_smul)

lemma actMod_apply {K : RingSh S} (M : ModSh K) (v : M x) :
    g.actMod M v = g.act M.sheets v := rfl

abbrev actCx (K : CxSh S) : K.stalk x ⟶ₖ K.stalk y where
  f i := g.actAdd (K.sheets i)
  comm h v := (g.act_map (K.d_map h) v).symm

lemma actCx_apply (K : CxSh S) (i v) :
    (g.actCx K).f i v = g.act (K.sheets i) v := rfl

@[simp] lemma id_actCx (K : CxSh S) : (id x).actCx K = .id _ :=
  Cx.Hom.ext fun i v => id_act (K.sheets i) v

lemma comp_actCx (h : S.Gen y z) (g : S.Gen x y) (K : CxSh S) :
    (h.comp g).actCx K = (h.actCx K).comp (g.actCx K) :=
  Cx.Hom.ext fun i v => comp_act h g (K.sheets i) v

lemma push_actCx (f : Geom S T) (K : CxSh T) :
    (g.push f).actCx K = g.actCx (f.pullCx K) :=
  Cx.Hom.ext fun i v => push_act g f (K.sheets i) v

lemma actCx_nat {K : CxSh S} {L : CxSh S} (u : K.Hom L) :
    (g.actCx L).comp (u.app x) = (u.app y).comp (g.actCx K) :=
  Cx.Hom.ext fun i v => g.act_map (u.map i) v

lemma actCx_arrow {K : CxSh T} {L : CxSh S} (u : K.Arrow L) :
    (g.actCx L).comp (u.app x) = (u.app y).comp ((g.push u.base).actCx K) := by
  rw [push_actCx]
  exact g.actCx_nat u.hom

lemma actCx_eval (K : CxSh S) (Z : Sh S) (t : Z x) :
    (g.actCx K).comp (K.sectionEval Z x t) = K.sectionEval Z y (g.act Z.sheets t) :=
  Cx.Hom.ext fun _ s => g.act_nat s t

lemma actCx_global (K : CxSh S) :
    (g.actCx K).comp (K.sectionEval (Sh.const S Unit) x ()) =
      K.sectionEval (Sh.const S Unit) y () := g.actCx_eval _ _ _

lemma actCx_const (K : Cx) : g.actCx (CxSh.const S K) = .id K :=
  Cx.Hom.ext fun _ v => g.act_const v

/-- Change endpoints by equalities. -/
def cast {x' y' : S.pt} (ex : x = x') (ey : y = y') : S.Gen x' y' :=
  (ofEq ey).comp (g.comp (ofEq ex.symm))

@[simp] lemma cast_rfl : g.cast rfl rfl = g := rfl

lemma cast_eq_iff {x' y' : S.pt} (ex : x = x') (ey : y = y') (h : S.Gen x' y') :
    g.cast ex ey = h ↔ g = h.cast ex.symm ey.symm := by
  subst x' y'; rfl

lemma cast_cast {x' y' x'' y'' : S.pt} (ex : x = x') (ey : y = y')
    (ex' : x' = x'') (ey' : y' = y'') :
    (g.cast ex ey).cast ex' ey' = g.cast (ex.trans ex') (ey.trans ey') := by
  cases ex; cases ey; cases ex'; cases ey'; rfl

lemma cast_comp {x' y' z' : S.pt} (h : S.Gen y z) (g : S.Gen x y)
    (ex : x = x') (ey : y = y') (ez : z = z') :
    (h.comp g).cast ex ez = (h.cast ey ez).comp (g.cast ex ey) := by
  subst x' y' z'; rfl

/-- Push with specified endpoints. -/
def send (f : Geom S T) (x' y' : T.pt) (ex : f x = x') (ey : f y = y') :
    T.Gen x' y' :=
  (g.push f).cast ex ey

lemma send_rfl (f : Geom S T) : g.send f _ _ rfl rfl = g.push f := rfl

lemma cast_send {x' y' : S.pt} (ex : x = x') (ey : y = y')
    (f : Geom S T) (x'' y'' : T.pt) (ex' : f x' = x'') (ey' : f y' = y'') :
    (g.cast ex ey).send f x'' y'' ex' ey' =
      g.send f x'' y'' ((congrArg f ex).trans ex') ((congrArg f ey).trans ey') := by
  subst x' y'; rfl

lemma send_cast (f : Geom S T) (x' y' x'' y'' : T.pt)
    (ex : f x = x') (ey : f y = y') (ex' : x' = x'') (ey' : y' = y'') :
    (g.send f x' y' ex ey).cast ex' ey' = g.send f x'' y'' (ex.trans ex') (ey.trans ey') := by
  cases ex'; cases ey'; rfl

lemma comp_send (h : S.Gen y z) (g : S.Gen x y) (f : Geom S T) (x' y' z' : T.pt)
    (ex : f x = x') (ey : f y = y') (ez : f z = z') :
    (h.comp g).send f x' z' ex ez =
      (h.send f y' z' ey ez).comp (g.send f x' y' ex ey) := by
  subst x' y' z'; exact comp_push ..

lemma send_send (f : Geom S T) (k : Geom T R) (x' y' : T.pt) (x'' y'' : R.pt)
    (ex : f x = x') (ey : f y = y') (ex' : k x' = x'') (ey' : k y' = y'') :
    (g.send f x' y' ex ey).send k x'' y'' ex' ey' =
      g.send (k.comp f) x'' y'' ((congrArg k ex).trans ex') ((congrArg k ey).trans ey') := by
  cases ex; cases ey; cases ex'; cases ey'; exact (push_comp ..).symm

end Site.Gen

open Site

/-- A natural transformation between geometric maps. -/
structure Geom.Trans (f f' : Geom S T) where
  app (p : S.pt) : T.Gen (f p) (f' p)
  good (U : T.Obj) :
    (f.over U).Map (f'.over U) (fun p => (app p).on)

namespace Geom.Trans

variable {f f' f'' : Geom S T} (τ : Trans f f')
variable {A : T.pt → Type*}

@[ext] lemma ext {τ υ : Trans f f'} (e : ∀ p, τ.app p = υ.app p) : τ = υ := by
  cases τ; cases υ
  congr; exact funext e

lemma natural {x y : S.pt} (g : S.Gen x y) :
    (g.push f').comp (τ.app x) = (τ.app y).comp (g.push f) :=
  Gen.ext fun U t => g.act_map (τ.good U) t

lemma map_pull (a : Sheets A) :
    (f.pullSheets a).Map (f'.pullSheets a) (fun p => (τ.app p).act a) :=
  f.from_pull fun U s _ _ hu =>
    (f'.pull_good (τ.good U hu) s.good).congr fun p _ => ((τ.app p).act_sec s _).symm

def map (a : Sheets A) : (f.pullSheets a).Hom (f'.pullSheets a) :=
  ⟨_, τ.map_pull a⟩

def mapCx (K : CxSh T) : (f.pullCx K).Hom (f'.pullCx K) where
  app p := (τ.app p).actCx K
  map i := τ.map_pull (K.sheets i)

def id (f : Geom S T) : Trans f f where
  app _ := .id _
  good _ := .id _

@[simp] lemma id_app (p : S.pt) : (id f).app p = .id _ := rfl

def comp (υ : Trans f' f'') (τ : Trans f f') : Trans f f'' where
  app p := (υ.app p).comp (τ.app p)
  good U := (υ.good U).comp (τ.good U)

@[simp] lemma comp_app (υ : Trans f' f'') (τ : Trans f f') (p : S.pt) :
    (υ.comp τ).app p = (υ.app p).comp (τ.app p) := rfl

def ofEq (h : f = f') : Trans f f' := h ▸ id f

@[simp] lemma ofEq_rfl : ofEq (f := f) rfl = id f := rfl

@[simp] lemma ofEq_app (h : f = f') (p : S.pt) :
    (ofEq h).app p = .ofEq (by rw [h]) := by cases h; rfl

def cast {k k' : Geom S T} (e : f = k) (e' : f' = k') : Trans k k' :=
  (ofEq e').comp (τ.comp (ofEq e.symm))

lemma cast_app {k k' : Geom S T} (e : f = k) (e' : f' = k') (p : S.pt) :
    (τ.cast e e').app p = (τ.app p).cast (by rw [e]) (by rw [e']) := by
  subst k k'; rfl

/-- Whisker with a map on the source site. -/
def pre (k : Geom R S) : Trans (f.comp k) (f'.comp k) where
  app p := τ.app (k p)
  good U := k.pull_map (τ.good U)

lemma pre_app (k : Geom R S) (p : R.pt) : (τ.pre k).app p = τ.app (k p) := rfl

/-- Whisker with a map on the target site. -/
def post (k : Geom T R) : Trans (k.comp f) (k.comp f') where
  app p := (τ.app p).push k
  good U := τ.map_pull (k.over U)

lemma post_app (k : Geom T R) (p : S.pt) :
    (τ.post k).app p = (τ.app p).push k := rfl

lemma exchange {k k' : Geom T R} (υ : Trans k k') :
    (υ.pre f').comp (τ.post k) = (τ.post k').comp (υ.pre f) :=
  ext fun p => (υ.natural (τ.app p)).symm

def inv (h : ∀ p, (τ.app p).IsIso) : Trans f' f where
  app p := (h p).inv
  good U _ _ hs := (τ.good U).reflect (fun p => (h p U).injective)
    (hs.congr fun p x => by rw [← Gen.comp_on, (h p).comp_inv, Gen.id_on])

@[simp] lemma inv_app (h : ∀ p, (τ.app p).IsIso) (p : S.pt) :
    (τ.inv h).app p = (h p).inv := rfl

@[simp] lemma comp_inv (h : ∀ p, (τ.app p).IsIso) :
    τ.comp (τ.inv h) = id _ := ext fun p => (h p).comp_inv

@[simp] lemma inv_comp (h : ∀ p, (τ.app p).IsIso) :
    (τ.inv h).comp τ = id _ := ext fun p => (h p).inv_comp

end Geom.Trans

/-! ## Topological site -/

variable {X : Type} [TopologicalSpace X] {x y : X}

namespace Site.Gen

lemma specializes (g : (TopSite X).Gen x y) : y ⤳ x :=
  specializes_iff_forall_open.mpr fun U h hx => (g.on (U := ⟨U,h⟩) ⟨hx⟩).down

def ofSpecializes (h : y ⤳ x) : (TopSite X).Gen x y where
  on {U} t := ⟨h.mem_open U.isOpen t.down⟩
  nat _ _ := rfl

instance : Subsingleton ((TopSite X).Gen x y) :=
  ⟨fun _ _ => ext fun _ _ => Subsingleton.elim ..⟩

end Site.Gen

namespace Geom.Trans

variable {f f' : Geom S (TopSite X)}

def ofSpecializes (h : ∀ p, f' p ⤳ f p) : Trans f f' where
  app p := .ofSpecializes (h p)
  good _ _ _ _ := TopSite.over_good _ _ _

instance : Subsingleton (Trans f f') :=
  ⟨fun _ _ => ext fun _ => Subsingleton.elim ..⟩

end Geom.Trans

/-! ## Arrows -/

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T} {C : CxSh R}

/-- Transport a coefficient-sheaf arrow against a transformation of its base map. -/
@[implicit_reducible] def along (u : A.Arrow B) {f : Geom T S} (τ : f.Trans u.base) : A.Arrow B :=
  ofHom f (u.hom.comp (τ.mapCx A))

variable {f : Geom T S}

lemma along_base (u : A.Arrow B) (τ : f.Trans u.base) :
    (u.along τ).base = f := rfl

lemma along_app (u : A.Arrow B) (τ : f.Trans u.base) (p : T.pt) :
    (u.along τ).app p = (u.app p).comp ((τ.app p).actCx A) := rfl

lemma along_id (u : A.Arrow B) : u.along (.id _) = u := by
  refine ext rfl fun p => heq_of_eq ?_
  rw [along_app, Geom.Trans.id_app, Gen.id_actCx, Cx.Hom.comp_id]

lemma along_comp (u : A.Arrow B) {f' : Geom T S} (υ : f'.Trans u.base) (τ : f.Trans f') :
    u.along (υ.comp τ) = (u.along υ).along τ := by
  refine ext rfl fun p => heq_of_eq ?_
  rw [along_app, Geom.Trans.comp_app, Gen.comp_actCx, ← Cx.Hom.comp_assoc]
  rfl

lemma along_congr {u u' : A.Arrow B} {f' : Geom T S}
    (e : u = u') (h : f = f') {τ : f.Trans u.base} {τ' : f'.Trans u'.base}
    (he : τ.cast h (congrArg _ e) = τ') :
    u.along τ = u'.along τ' := by
  subst u' f' τ'
  rfl

lemma along_eq_iff {u u' : A.Arrow B} (τ : u'.base.Trans u.base) :
    u.along τ = u' ↔ ∀ p, (u.app p).comp ((τ.app p).actCx A) = u'.app p := by
  refine ⟨fun h p => ?_, fun h => ext rfl fun p => heq_of_eq (h p)⟩
  have : HEq ((u.along τ).app p) (u'.app p) := by rw [h]
  exact eq_of_heq this

lemma comp_along (v : B.Arrow C) (u : A.Arrow B) (τ : f.Trans u.base) :
    v.comp (u.along τ) = (v.comp u).along (τ.pre v.base) := rfl

lemma along_comp_arrow (v : B.Arrow C) (u : A.Arrow B) {k : Geom R T}
    (τ : k.Trans v.base) :
    (v.along τ).comp u = (v.comp u).along (τ.post u.base) := by
  refine ext rfl fun p => heq_of_eq ?_
  change ((v.app p).comp ((τ.app p).actCx B)).comp (u.app (k p)) = _
  rw [Cx.Hom.comp_assoc, Gen.actCx_arrow, ← Cx.Hom.comp_assoc]
  rfl

lemma const_along {K : Cx} {L : Cx} {f' : Geom T S} (k : K ⟶ₖ L) (τ : f.Trans f') :
    (const f' k).along τ = const f k := by
  refine ext rfl fun p => heq_of_eq ?_
  change k.comp ((τ.app p).actCx (.const _ K)) = k
  rw [Gen.actCx_const]
  rfl

end CxSh.Arrow

/-! ## Transformations on diagrams -/

section

variable {J : Type*} [Category* J]
variable {U V : Sites J}

/-- Pointwise form of naturality. -/
lemma Sites.Map.natural_pt (f : U.Map V) {i j : J} (a : i ⟶ j) (p : (U.obj i).pt) :
    V.map a (f.app i p) = f.app j (U.map a p) :=
  congrArg (fun k => k.pt p) (f.naturality a)

/-- Transformation between maps of diagrams of sites. -/
structure Sites.Map.Trans (f f' : U.Map V) where
  app i : (f.app i).Trans (f'.app i)
  natural {i j : J} (a : i ⟶ j) (p : (U.obj i).pt) :
    ((app i).app p).send (V.map a) _ _ (f.natural_pt a p) (f'.natural_pt a p) =
      (app j).app (U.map a p)

namespace Sites.Map.Trans

variable {f f' : U.Map V}

@[ext] lemma ext {τ υ : Trans f f'}
    (h : ∀ i, τ.app i = υ.app i) : τ = υ := by
  cases τ; cases υ
  congr; exact funext h

lemma naturality (τ : Trans f f') {i j : J} (a : i ⟶ j) :
    ((τ.app i).post (V.map a)).cast (f.naturality a) (f'.naturality a) =
      (τ.app j).pre (U.map a) := by
  refine Geom.Trans.ext fun p => ?_
  rw [Geom.Trans.cast_app]
  exact τ.natural a p

lemma id_send_aux (g : Geom S T) (x : S.pt) (y : T.pt) (h : g x = y) :
    (Gen.id x).send g y y h h = .id y := by subst y; exact Gen.id_push ..

def id (f : U.Map V) : f.Trans f where
  app i := .id (f.app i)
  natural _ _ := id_send_aux ..

@[simp] lemma id_app (i : J) : (id f).app i = .id _ := rfl

def comp {f'' : U.Map V} (υ : f'.Trans f'') (τ : f.Trans f') :
    f.Trans f'' where
  app i := (υ.app i).comp (τ.app i)
  natural a p := by
    rw [Geom.Trans.comp_app, Gen.comp_send _ _ _ _ _ _ _ (f'.natural_pt a p),
      τ.natural, υ.natural, Geom.Trans.comp_app]

@[simp] lemma comp_app {f'' : U.Map V} (υ : f'.Trans f'') (τ : f.Trans f') (i : J) :
    (υ.comp τ).app i = (υ.app i).comp (τ.app i) := rfl

def ofEq (e : f = f') : f.Trans f' := e ▸ id f

def cast (τ : f.Trans f') {g g' : U.Map V} (e : f = g) (e' : f' = g') :
    g.Trans g' :=
  (ofEq e').comp (τ.comp (ofEq e.symm))

lemma cast_app (τ : f.Trans f') {g g' : U.Map V} (e : f = g) (e' : f' = g') (i : J) :
    (τ.cast e e').app i = (τ.app i).cast (by rw [e]) (by rw [e']) := by
  subst g g'; rfl

variable {W : Sites J}

def pre (τ : f.Trans f') (k : W.Map U) : (f.comp k).Trans (f'.comp k) where
  app i := (τ.app i).pre (k.app i)
  natural {i j} a p := by
    have h (q : (U.obj j).pt) (e : U.map a (k.app i p) = q) :
        ((τ.app i).app (k.app i p)).send (V.map a) (f.app j q) (f'.app j q)
          (by rw [f.natural_pt, e]) (by rw [f'.natural_pt, e]) = (τ.app j).app q := by
      subst q; exact τ.natural a _
    exact h _ (k.natural_pt a p)

private lemma send_move {g g' : Geom S T} (h : g = g')
    {x y : S.pt} (u : S.Gen x y) (x' y' : T.pt)
    (ex : g x = x') (ey : g y = y') :
    u.send g x' y' ex ey = u.send g' x' y' (h ▸ ex) (h ▸ ey) := by subst g'; rfl

def post (τ : f.Trans f') (k : V.Map W) : (k.comp f).Trans (k.comp f') where
  app i := (τ.app i).post (k.app i)
  natural {i j} a p := by
    refine (Gen.send_send ((τ.app i).app p) (k.app i) (W.map a)
      _ _ _ _ rfl rfl _ _).trans ?_
    refine (send_move (k.naturality a) _ _ _ _ _).trans ?_
    refine (Gen.send_send _ _ _ _ _ _ _ (f.natural_pt a p) (f'.natural_pt a p)
      rfl rfl).symm.trans ?_
    rw [τ.natural a p]
    rfl

/-- Restriction of diagrams. -/
def restrict (τ : f.Trans f') {I : Type*} [Category* I] (k : I ⥤ J) :
    (f.pre k).Trans (f'.pre k) where
  app i := τ.app (k.obj i)
  natural a p := τ.natural (k.map a) p

end Sites.Map.Trans

namespace Coeffs.Arrow

variable {A : Coeffs U} {B : Coeffs V} {f : V.Map U}

/-- Transport a coefficient-system arrow against a transformation of its base map. -/
@[implicit_reducible] def along (u : A.Arrow B) (τ : f.Trans u.base) : A.Arrow B where
  app i := (u.app i).along (τ.app i)
  naturality a := by
    erw [CxSh.Arrow.comp_along, CxSh.Arrow.along_comp_arrow]
    exact (CxSh.Arrow.along_congr (u.naturality a).symm (f.naturality a) (τ.naturality a)).symm

lemma along_base (u : A.Arrow B) (τ : f.Trans u.base) : (u.along τ).base = f := rfl

lemma along_app (u : A.Arrow B) (τ : f.Trans u.base) (i : J) :
    (u.along τ).app i = (u.app i).along (τ.app i) := rfl

lemma along_eq_iff {u u' : A.Arrow B} (τ : u'.base.Trans u.base) :
    u.along τ = u' ↔ ∀ i p,
      ((u.app i).app p).comp (((τ.app i).app p).actCx (A.obj i)) = (u'.app i).app p := by
  constructor
  · intro h i
    exact (CxSh.Arrow.along_eq_iff (τ.app i)).mp (congrArg (fun a => a.app i) h)
  · intro h
    ext i
    exact (CxSh.Arrow.along_eq_iff _).mpr (h i)

lemma along_id (u : A.Arrow B) : u.along (.id _) = u := by
  ext i; exact CxSh.Arrow.along_id ..

lemma along_comp (u : A.Arrow B) {f' : V.Map U}
    (υ : f'.Trans u.base) (τ : f.Trans f') :
    u.along (υ.comp τ) = (u.along υ).along τ := by
  ext i; exact CxSh.Arrow.along_comp ..

variable {W : Sites J} {C : Coeffs W}

lemma comp_along (v : B.Arrow C) (u : A.Arrow B) (τ : f.Trans u.base) :
    v.comp (u.along τ) = (v.comp u).along (τ.pre v.base) := by
  ext i; exact CxSh.Arrow.comp_along ..

lemma along_comp_arrow (v : B.Arrow C) (u : A.Arrow B) {k : W.Map V}
    (τ : k.Trans v.base) :
    (v.along τ).comp u = (v.comp u).along (τ.post u.base) := by
  ext i; exact CxSh.Arrow.along_comp_arrow ..

lemma const_along {K : Cx} {L : Cx} {f' : V.Map U} (k : K ⟶ₖ L) (τ : f.Trans f') :
    (const f' k).along τ = const f k := by
  ext i; exact CxSh.Arrow.const_along ..

end Coeffs.Arrow

end

end OAI.NumberTheory.Transcendence
