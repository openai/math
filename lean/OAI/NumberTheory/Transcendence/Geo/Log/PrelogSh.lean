module

public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Sheaf pre-log structures

All on concrete sites. `P : PrelogSh A` has `P.stalk p : Prelog (A p)`,
with sheets on the monoids `P.M`. `P.IsLog` is the usual log condition
(checked on stalks; we also prove on sections). Over any ringed geometry
`a : RingSh.Map f A B`, a morphism is `φ : P.Map Q a`; `φ.stalk p`
is the pre-log ring morphism and `φ.map p` the monoid morphism.
`φ.rawMap` works like `RingSh.Map.rawMap`, allowing commutative square statements
without base equality transports.

Use `def`, not abbrev, when defining a `PrelogSh` (compare `RingSh` advice).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v w

structure PrelogSh {X : Site.{u}} (A : RingSh.{u,v} X) where
  stalk (p : X.pt) : Prelog.{v,w} (A p)
  sheets : Sheets (fun p => (stalk p).M)
  hasMul : sheets.HasMul
  good : sheets.Map A.sheets (fun p => (stalk p).α)

attribute [instance] PrelogSh.hasMul

namespace PrelogSh

variable {X : Site} {Y : Site} {Z : Site}
variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

variable (P : PrelogSh A)

abbrev M (p : X.pt) := (P.stalk p).M
abbrev α (p : X.pt) := (P.stalk p).α

def IsLog : Prop := ∀ p, (P.stalk p).IsLog

abbrev Fam := X.Fam P.M
abbrev Good {U : X.Obj} := P.sheets.Good (U := U)
abbrev Raw := ∀ p, P.M p

/-- `α` on discontinuous sections. -/
def raw : P.Raw →* A.Raw where
  toFun x p := P.α p (x p)
  map_one' := funext fun p => map_one (P.α p)
  map_mul' _ _ := funext fun p => map_mul (P.α p) _ _

lemma raw_apply (x : P.Raw) (p : X.pt) : P.raw x p = P.α p (x p) := rfl

def Injective : Prop := ∀ p, Function.Injective (P.α p)

lemma Injective.raw {P : PrelogSh A} (h : P.Injective) : Function.Injective P.raw :=
  fun _ _ e => funext fun p => h p (congrFun e p)

/-- Morphism over a ringed geometry. -/
@[ext]
structure Map (Q : PrelogSh B) (a : RingSh.Map f A B) where
  stalk (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) (a p)
  good : (f.pullSheets P.sheets).Map Q.sheets (fun p => (stalk p).map)

variable {P}
variable {Q : PrelogSh B} {R : PrelogSh C}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}

namespace Map

variable (ψ : Q.Map R b) (φ : P.Map Q a)

abbrev map (p : Y.pt) := (φ.stalk p).map

lemma comm (p : Y.pt) (m : P.M (f p)) :
    Q.α p (φ.map p m) = a p (P.α (f p) m) :=
  (φ.stalk p).comm m

def rawMap : P.Raw →* Q.Raw where
  toFun x p := φ.map p (x (f p))
  map_one' := funext fun p => map_one (φ.map p)
  map_mul' _ _ := funext fun p => map_mul (φ.map p) _ _

lemma rawMap_apply (x : P.Raw) (p : Y.pt) :
    φ.rawMap x p = φ.map p (x (f p)) := rfl

@[simp] lemma comm_raw (x : P.Raw) :
    Q.raw (φ.rawMap x) = a.rawMap (P.raw x) :=
  funext fun p => φ.comm p _

def stalk' (p : Y.pt) (q : X.pt) (e : f p = q) :
    (P.stalk q).Hom (Q.stalk p) (a.stalk' p q e) := by
  subst q
  exact φ.stalk p

@[simp] lemma stalk'_rfl (p : Y.pt) : φ.stalk' p _ rfl = φ.stalk p := rfl

lemma rawMap_apply' (x : P.Raw) (p : Y.pt) (q : X.pt) (e : f p = q) :
    φ.rawMap x p = (φ.stalk' p q e).map (x q) := by subst q; rfl

lemma stalk'_eq_of_rawMap {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ' : P.Map Q a') (h : ∀ x, φ.rawMap x = φ'.rawMap x)
    (p : Y.pt) (q : X.pt) (e : f p = q) (e' : f' p = q) :
    (φ.stalk' p q e).map = (φ'.stalk' p q e').map := by
  classical
  ext m
  have H := congrFun (h (Function.update 1 q m)) p
  rwa [φ.rawMap_apply' _ _ _ e, φ'.rawMap_apply' _ _ _ e', Function.update_self] at H

lemma ext_raw {φ φ' : P.Map Q a} (h : ∀ x, φ.rawMap x = φ'.rawMap x) : φ = φ' :=
  Map.ext (funext fun p => Prelog.Hom.ext (φ.stalk'_eq_of_rawMap φ' h p _ rfl rfl))

lemma ext_of_inj (h : Q.Injective) (φ φ' : P.Map Q a) : φ = φ' :=
  ext_raw fun _ => h.raw (by rw [comm_raw, comm_raw])

def id (P : PrelogSh A) : P.Map P (RingSh.Map.id A) where
  stalk p := Prelog.Hom.id _
  good := by rw [Geom.pull_id]; exact Sheets.Map.id _

@[simp] lemma id_stalk (p : X.pt) : (id P).stalk p = Prelog.Hom.id _ := rfl

@[simp] lemma id_rawMap : (id P).rawMap = MonoidHom.id _ := rfl

def comp (ψ : Q.Map R b) (φ : P.Map Q a) : P.Map R (b.comp a) where
  stalk p := (ψ.stalk p).comp (φ.stalk (g p))
  good := φ.good.pull_trans ψ.good

lemma comp_stalk (p : Z.pt) :
    (ψ.comp φ).stalk p = (ψ.stalk p).comp (φ.stalk (g p)) := rfl

lemma comp_stalk'_map (p : Z.pt) (q : Y.pt) (r : X.pt)
    (e : g p = q) (e' : f q = r) :
    ((ψ.comp φ).stalk' p r ((congrArg f e).trans e')).map =
      (ψ.stalk' p q e).map.comp (φ.stalk' q r e').map := by
  subst q r; rfl

@[simp] lemma comp_rawMap_apply (x : P.Raw) :
    (ψ.comp φ).rawMap x = ψ.rawMap (φ.rawMap x) := rfl

def castBase {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) : P.Map Q a' := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact φ

@[simp] lemma castBase_rawMap {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) :
    (φ.castBase a' e h).rawMap = φ.rawMap := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl

def compAs {g' : Geom Z X} (c : RingSh.Map g' A C) (e : f.comp g = g')
    (h : ∀ s, c.rawMap s = b.rawMap (a.rawMap s)) : P.Map R c :=
  (ψ.comp φ).castBase c e h

@[simp] lemma compAs_rawMap_apply {g' : Geom Z X} (c : RingSh.Map g' A C) (e : f.comp g = g')
    (h : ∀ s, c.rawMap s = b.rawMap (a.rawMap s)) (x : P.Raw) :
    (ψ.compAs φ c e h).rawMap x = ψ.rawMap (φ.rawMap x) := by
  unfold compAs
  erw [castBase_rawMap, comp_rawMap_apply]

def ofInj (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h : ∀ p m, Q.α p (i p m) = a p (P.α (f p) m)) (hinj : Q.Injective) :
    P.Map Q a where
  stalk p := Prelog.Hom.ofInj (i p) (h p) (hinj p)
  good := by
    intro _ _ hg
    exact Q.good.reflect hinj <|
      (a.good (f.pull_map P.good hg)).congr fun p _ => (h p _).symm

@[simp] lemma ofInj_map_apply (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h hinj) (p : Y.pt) (m : P.M (f p)) : (ofInj a i h hinj).map p m = i p m := rfl

end Map

/-- Pullback (without logifying). -/
@[implicit_reducible]
def push (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B where
  stalk p := (P.stalk (f p)).push (a p)
  sheets := f.pullSheets P.sheets
  hasMul := f.pull_hasMul P.sheets
  good := a.good.comp (f.pull_map P.good)

def pushMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.push a) a where
  stalk p := (P.stalk (f p)).pushHom (a p)
  good := Sheets.Map.id _

lemma pushMap_map (p : Y.pt) : (P.pushMap a).map p = MonoidHom.id _ := rfl

def Map.push (φ : P.Map Q a) : (P.push a).Map Q (RingSh.Map.id B) where
  stalk p := (φ.stalk p).push
  good := by rw [Geom.pull_id]; exact φ.good

lemma Map.push_map (φ : P.Map Q a) (p : Y.pt) : φ.push.map p = φ.map p := rfl

@[implicit_reducible]
def triv (A : RingSh X) : PrelogSh A where
  stalk p := Prelog.triv (A p)
  sheets := Sheets.const X Unit
  hasMul := {
    one := Sheets.global_const X ()
    mul := fun _ _ _ _ _ => Sheets.global_const X () _ }
  good := fun _ _ _ => A.good_one

def trivMap (Q : PrelogSh B) (a : RingSh.Map f A B) : (triv A).Map Q a where
  stalk p := Prelog.trivHom _ (a p)
  good := fun _ _ _ => Q.sheets.good_one _

instance : Subsingleton ((triv A).Map Q a) :=
  ⟨fun _ _ => Map.ext (funext fun _ =>
    Subsingleton.elim (α := Prelog.Hom (Prelog.triv _) _ _) _ _)⟩

section Inj

variable (L : ∀ p, Prelog (A p))
variable (hi : ∀ p, Function.Injective (L p).α)

/-- Every element occurs in a section with regular α. -/
def HasSections : Prop :=
  ∀ (p : X.pt) (m : (L p).M), ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : X.Fam (fun q => (L q).M) U), A.Good (fun q y => (L q).α (s q y)) ∧ s p x = m

variable (hs : HasSections L)

include hi hs in
@[implicit_reducible]
def ofInj : PrelogSh A where
  stalk := L
  sheets := {
    Good := fun s => A.Good (fun q y => (L q).α (s q y))
    res f _ h := A.sheets.res f h
    locality h := A.sheets.locality h
    exists_good m := hs _ m
    local_eq h h' _ x e := by
      obtain ⟨V, y, i, e, hh⟩ := A.sheets.local_eq h h' x (congrArg _ e)
      exact ⟨V, y, i, e, fun q z => hi q (hh q z)⟩ }
  hasMul := {
    one _ := A.good_one.congr fun p _ => (map_one (L p).α).symm
    mul _ _ _ h h' := (A.good_mul h h').congr fun p _ => (map_mul (L p).α _ _).symm }
  good _ _ h := h

end Inj

section Sub

variable (S : ∀ p, Submonoid (A p))

def IsOpenSub : Prop :=
  ∀ (p : X.pt) (a : A p), a ∈ S p → ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : A.Fam U), A.Good s ∧ s p x = a ∧ ∀ q y, s q y ∈ S q

@[implicit_reducible]
def submonoid (h : IsOpenSub S) : PrelogSh A :=
  ofInj (fun p => Prelog.submonoid (S p)) (fun _ => Subtype.val_injective) fun p m => by
    obtain ⟨U, x, s, hs, hx, h⟩ := h p _ m.property
    exact ⟨U, x, fun q y => ⟨_, h q y⟩, hs, Subtype.ext hx⟩

lemma submonoid_injective (h) : (submonoid S h).Injective :=
  fun _ => Subtype.val_injective

lemma submonoid_isLog (h) (hu : ∀ p (u : (A p)ˣ), (u : A p) ∈ S p) :
    (submonoid S h).IsLog :=
  fun p => Prelog.submonoid_isLog (hu p)

end Sub

lemma hasSections_units (A : RingSh X) :
    HasSections (fun p => Prelog.units (A p)) := by
  intro p u
  change (A p)ˣ at u
  obtain ⟨U, x, s, hs, hx⟩ := A.sheets.exists_good (u : A p)
  obtain ⟨V, y, i, rfl, t, ht, hy⟩ := A.sheets.exists_good_over x (↑u⁻¹ : A p)
  obtain ⟨W, z, j, rfl, h⟩ := A.sheets.local_eq
    (A.good_mul (hs.res i) ht) A.good_one y
    (by change s _ _ * t p y = 1; rw [hx, hy, Units.mul_inv])
  exact ⟨W, z, fun q w => Units.mkOfMulEqOne _ _ (h q w),
    (hs.res i).res j, Units.ext hx⟩

/-- Units log structure. -/
@[implicit_reducible]
def units (A : RingSh X) : PrelogSh A :=
  ofInj (fun p => Prelog.units (A p)) (fun _ => Units.val_injective) (hasSections_units A)

lemma units_isLog (A : RingSh X) : (units A).IsLog :=
  fun p => Prelog.units_isLog (A p)

lemma units_injective (A : RingSh X) : (units A).Injective :=
  fun _ => Units.val_injective

def unitsMap (a : RingSh.Map f A B) : (units A).Map (units B) a :=
  Map.ofInj a (fun p => Units.map (a p)) (fun _ _ => rfl) (units_injective B)

lemma unitsMap_map (p : Y.pt) : (unitsMap a).map p = Units.map (a p) := rfl

namespace IsLog

variable (h : P.IsLog)

include h in
lemma good_of_units {U : X.Obj} {s : P.Fam U}
    (hs : A.Good (fun p x => P.α p (s p x)))
    (hu : ∀ p x, IsUnit (P.α p (s p x))) : P.Good s := by
  apply P.sheets.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := P.sheets.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, he⟩ := A.sheets.local_eq (hs.res i) (P.good ht) y
    (congrArg _ e.symm)
  refine ⟨W, z, j ≫ i, X.map_comp .., (ht.res j).congr fun q w => ?_⟩
  rw [X.map_comp]
  exact ((h q).inj (hu q _) (he q w)).symm

lemma good_unit : (units A).sheets.Map P.sheets (fun p => (h p).unit) := by
  intro U s hs
  apply h.good_of_units
  · exact ((units A).good hs).congr fun p _ => ((h p).α_unit _).symm
  · exact fun p _ => (((h p).α_unit _).symm ▸ Units.isUnit _)

lemma raw_unique_of_units (hq : Q.IsLog) (hu : ∀ p m, IsUnit (P.α p m))
    {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ : P.Map Q a) (φ' : P.Map Q a') (he : ∀ s, a.rawMap s = a'.rawMap s)
    (m : P.Raw) : φ.rawMap m = φ'.rawMap m := by
  funext p
  apply (hq p).inj
  · rw [Map.rawMap_apply, Map.comm]; exact (hu _ _).map _
  · change Q.raw _ p = Q.raw _ p
    rw [Map.comm_raw, Map.comm_raw, he]

lemma unique_units (hq : Q.IsLog) (φ φ' : (units A).Map Q a) : φ = φ' :=
  Map.ext_raw (hq.raw_unique_of_units (fun _ _ => Units.isUnit _) φ φ' (fun _ => rfl))

end IsLog

def fromUnits (hq : Q.IsLog) (a : RingSh.Map f A B) : (units A).Map Q a where
  stalk p := Prelog.unitsHom (hq p) (a p)
  good := hq.good_unit.comp (unitsMap a).good

section Sections

variable {D : X.pt → Type*} {d : Sheets D} {E : Y.pt → Type*} {e : Sheets E}

abbrev Over (P : PrelogSh A) (d : Sheets D) := d.Hom P.sheets
abbrev Sec (P : PrelogSh A) := P.sheets.Sec
abbrev Sections (P : PrelogSh A) := P.sheets.Sections

lemma good_pow {U : X.Obj} {s : P.Fam U} (h : P.Good s) (n : ℕ) :
    P.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.sheets.good_one _
  | succ _ ih => rw [pow_succ]; exact Sheets.Good.mul ih h

instance : Pow (P.Over d) ℕ :=
  ⟨fun s n => ⟨s.app ^ n, fun _ _ h => good_pow (s.map h) n⟩⟩

instance : CommMonoid (P.Over d) :=
  Function.Injective.commMonoid Sheets.Hom.app Sheets.Hom.app_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma pow_app (s : P.Over d) (n : ℕ) : (s ^ n).app = s.app ^ n := rfl

variable (P)

/-- Sections form a pre-log ring. -/
abbrev over (d : Sheets D) : Prelog (A.Over d) where
  M := P.Over d
  α := {
    toFun := fun s => ⟨_, P.good.comp s.map⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (P.α p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ => map_mul (P.α p) _ _) }

abbrev sec (U : X.Obj) : Prelog (A.Sec U) := P.over _
abbrev sections : Prelog A.Sections := P.over _

@[simp] lemma over_α_apply (s : P.Over d) (p : X.pt) (x : D p) :
    (P.over d).α s p x = P.α p (s p x) := rfl

def eval (d : Sheets D) (p : X.pt) (x : D p) :
    (P.over d).Hom (P.stalk p) (A.eval d p x) where
  map := {
    toFun := fun s => s p x
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  comm _ := rfl

abbrev germ (U : X.Obj) (p : X.pt) (x : X.ptOver U p) :=
  P.eval (X.chart U) p x

@[simp] lemma eval_map (p : X.pt) (x : D p) (s : P.Over d) :
    (P.eval d p x).map s = s p x := rfl

variable {P}

lemma IsLog.over (h : P.IsLog) (d : Sheets D) : (P.over d).IsLog := by
  intro u
  let t : (units A).Over d := {
    app p x := Units.map (A.eval d p x) u
    map := by exact u.val.map }
  refine ⟨⟨_, h.good_unit.comp t.map⟩,
    Sheets.Hom.ext (funext fun p => funext fun x => (h p).α_unit (t p x)), ?_⟩
  intro m hm
  refine Sheets.Hom.ext (funext fun p => funext fun x => (h p).eq_unit ?_)
  exact congrArg (fun s => s p x) hm

def Map.over (φ : P.Map Q a) (m : e.Hom (f.pullSheets d)) :
    (P.over d).Hom (Q.over e) (a.over m) where
  map := {
    toFun := fun s => ⟨_, φ.good.comp ((f.pull_map s.map).comp m.map)⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (φ.map p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ =>
      map_mul (φ.map p) _ _) }
  comm _ := Sheets.Hom.ext (funext fun p => funext fun _ => φ.comm p _)

def Map.sec (φ : P.Map Q a) {U : X.Obj} {V : Y.Obj} (m : (f.over U).Sec V) :
    (P.sec U).Hom (Q.sec V) (a.sec m) :=
  φ.over { app := m, map := by rw [Geom.pull_chart]; exact m.map }

def Map.sections (φ : P.Map Q a) : P.sections.Hom Q.sections a.sections :=
  φ.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := fun U _ _ => f.pull_global (Sheets.global_const X ()) U }

@[simp] lemma Map.over_map_apply (φ : P.Map Q a) (m : e.Hom (f.pullSheets d))
    (s : P.Over d) (p : Y.pt) (x : E p) :
    (φ.over m).map s p x = φ.map p (s (f p) (m p x)) := rfl

@[simp] lemma Map.sections_map_apply (φ : P.Map Q a) (s : P.Sections) (p : Y.pt) (x : Unit) :
    φ.sections.map s p x = φ.map p (s (f p) x) := rfl

end Sections

end PrelogSh

/-- A sheaf of pre-log rings, bundled. -/
structure PLRingSh (X : Site.{u}) where
  A : RingSh.{u,v} X
  log : PrelogSh.{u,v,w} A

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

abbrev PrelogSh.bundle {A : RingSh X} (P : PrelogSh A) : PLRingSh X := ⟨A, P⟩

namespace PLRingSh

variable (P : PLRingSh X)

abbrev M := P.log.M
abbrev α := P.log.α

abbrev stalk (p : X.pt) : PLRing := (P.log.stalk p).bundle

abbrev over {D : X.pt → Type*} (d : Sheets D) : PLRing := (P.log.over d).bundle

abbrev sec (U : X.Obj) : PLRing := (P.log.sec U).bundle

abbrev sections : PLRing := P.log.sections.bundle

abbrev raw : PLRing where
  A := P.A.Raw
  log := { M := P.log.Raw, α := P.log.raw }

structure Map (Q : PLRingSh Y) (f : Geom Y X) where
  ring : RingSh.Map f P.A Q.A
  log : P.log.Map Q.log ring

namespace Map

variable {P}
variable {Q : PLRingSh Y} {R : PLRingSh Z}

abbrev stalk (φ : P.Map Q f) (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) :=
  (φ.log.stalk p).bundle

abbrev raw (φ : P.Map Q f) : P.raw.Hom Q.raw :=
  ⟨φ.ring.rawMap, φ.log.rawMap, φ.log.comm_raw⟩

abbrev over (φ : P.Map Q f) {D : X.pt → Type*} {d : Sheets D}
    {E : Y.pt → Type*} {e : Sheets E} (m : e.Hom (f.pullSheets d)) :
    (P.over d).Hom (Q.over e) :=
  (φ.log.over m).bundle

abbrev sec (φ : P.Map Q f) {U : X.Obj} {V : Y.Obj} (m : (f.over U).Sec V) :
    (P.sec U).Hom (Q.sec V) := (φ.log.sec m).bundle

abbrev sections (φ : P.Map Q f) : P.sections.Hom Q.sections := φ.log.sections.bundle

@[ext] lemma ext {φ φ' : P.Map Q f} (h : φ.raw = φ'.raw) : φ = φ' := by
  rcases φ with ⟨a, u⟩
  rcases φ' with ⟨b, v⟩
  obtain rfl : a = b := RingSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.ring h))
  obtain rfl : u = v := PrelogSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.map h))
  rfl

def id (P : PLRingSh X) : P.Map P (Geom.id X) := ⟨_, PrelogSh.Map.id _⟩

def comp (ψ : Q.Map R g) (φ : P.Map Q f) : P.Map R (f.comp g) := ⟨_, ψ.log.comp φ.log⟩

def castBase (φ : P.Map Q f) {f' : Geom Y X} (e : f = f') : P.Map Q f' := e ▸ φ

@[simp] lemma id_raw : (id P).raw = PLRing.Hom.id _ := rfl

@[simp] lemma comp_raw (ψ : Q.Map R g) (φ : P.Map Q f) :
    (ψ.comp φ).raw = ψ.raw.comp φ.raw := rfl

@[simp] lemma castBase_raw (φ : P.Map Q f) {f' : Geom Y X} (e : f = f') :
    (φ.castBase e).raw = φ.raw := by subst f'; rfl

end Map

@[implicit_reducible]
def pull (f : Geom Y X) : PLRingSh Y :=
  (P.log.push (RingSh.Map.pull f P.A)).bundle

def Map.pull (f : Geom Y X) : P.Map (P.pull f) f :=
  ⟨RingSh.Map.pull f P.A, P.log.pushMap _⟩

end PLRingSh

variable {A : RingSh X} {B : RingSh Y} {P : PrelogSh A} {Q : PrelogSh B}

abbrev PrelogSh.Map.bundle {a : RingSh.Map f A B} (φ : P.Map Q a) :
    P.bundle.Map Q.bundle f := ⟨a, φ⟩

@[implicit_reducible]
def PrelogSh.const (X : Site) {K : Type*} [CommRing K] (P : Prelog K) :
    PrelogSh (RingSh.const X K) where
  stalk _ := P
  sheets := Sheets.const X P.M
  hasMul := ⟨Sheets.global_const X 1, Sheets.map₂_const X (fun a b : P.M => a * b)⟩
  good := Sheets.map_const X P.α

@[implicit_reducible]
def PLRingSh.const (X : Site) (K : PLRing) : PLRingSh X :=
  (PrelogSh.const X K.log).bundle

def PLRingSh.Map.const {K : PLRing} {L : PLRing} (f : Geom Y X) (φ : K.Hom L) :
    (PLRingSh.const X K).Map (PLRingSh.const Y L) f where
  ring := {
    stalk _ := φ.ring
    good := by
      change (f.pullSheets (Sheets.const X K.A)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_const Y φ.ring }
  log := {
    stalk _ := by exact φ.log
    good := by
      change (f.pullSheets (Sheets.const X K.M)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_const Y φ.log.map }

end OAI.NumberTheory.Transcendence
