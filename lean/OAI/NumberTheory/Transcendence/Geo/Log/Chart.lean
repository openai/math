module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Charts on log schemes

We use "chart" in a permissive sense: a morphism from a pre-log ring B
to global sections. In particular we reserve "strict chart" for when
this actually generates the log structure with no extra relations
(after logification).

`c : LogSch.Chart B S` has a classifying scheme morphism
`c.geom : S.X ⟶ Sp B.A`. We prove the universal property of
`LogSch.affine B`, or more generally any strict chart with
`c.geom` an isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace PLRingSh

-- Low-priority fallbacks for unification of iterated field projections.
section
variable (S : LogSch)

@[reducible]
instance (priority := 10) instCommRingStalk (x : S.site.pt) : CommRing (S.PL.stalk x).A :=
  (S.PL.stalk x).ring

@[reducible]
instance (priority := 10) instCommMonoidStalk (x : S.site.pt) :
    CommMonoid (S.PL.stalk x).M :=
  (S.PL.stalk x).log.monoid
end

variable {X : Site} {Y : Site} {Z : Site}

/-- A (not necessarily strict) chart: a map on pre-log structures
from a constant base. -/
@[ext]
structure Chart (B : PLRing) (P : PLRingSh X) where
  stalk (p : X.pt) : B.Hom (P.stalk p)
  global_ring (a : B.A) : P.A.sheets.Global (fun p => (stalk p).ring a)
  global_map (m : B.M) : P.log.sheets.Global (fun p => (stalk p).map m)

namespace Chart

variable {A : PLRing} {B : PLRing} {C : PLRing}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

def IsStrict (c : Chart B P) : Prop := ∀ p, (c.stalk p).log.IsStrict

def pre (c : Chart B P) (u : A.Hom B) : Chart A P where
  stalk p := (c.stalk p).comp u
  global_ring a := c.global_ring (u.ring a)
  global_map m := c.global_map (u.map m)

def post (c : Chart B P) (φ : P.Map Q f) : Chart B Q where
  stalk p := (φ.stalk p).comp (c.stalk (f p))
  global_ring a := φ.ring.good.global (f.pull_global (c.global_ring a))
  global_map m := φ.log.good.global (f.pull_global (c.global_map m))

variable (c : Chart B P)

@[simp] lemma pre_stalk (u : A.Hom B) (p : X.pt) :
    (c.pre u).stalk p = (c.stalk p).comp u := rfl

@[simp] lemma post_stalk (φ : P.Map Q f) (p : Y.pt) :
    (c.post φ).stalk p = (φ.stalk p).comp (c.stalk (f p)) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

lemma pre_pre (u : A.Hom B) (v : C.Hom A) :
    (c.pre u).pre v = c.pre (u.comp v) := rfl

lemma post_post (φ : P.Map Q f) (ψ : Q.Map R g) :
    (c.post φ).post ψ = c.post (ψ.comp φ) := rfl

lemma post_pre (φ : P.Map Q f) (u : A.Hom B) :
    (c.post φ).pre u = (c.pre u).post φ := rfl

lemma post_castBase (φ : P.Map Q f) {f' : Geom Y X} (e : f = f') :
    c.post (φ.castBase e) = c.post φ := by subst f'; rfl

lemma IsStrict.pre {c : Chart B P} (hc : c.IsStrict) {u : A.Hom B}
    (h : u.log.IsStrict) : (c.pre u).IsStrict :=
  fun p => (hc p).comp h

lemma IsStrict.post {c : Chart B P} (hc : c.IsStrict) {φ : P.Map Q f}
    (h : φ.log.IsStrict) : (c.post φ).IsStrict :=
  fun p => (h p).comp (hc (f p))

def ring : B.A →+* P.A.Raw where
  toFun a p := (c.stalk p).ring a
  map_one' := funext fun p => map_one (c.stalk p).ring
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).ring _ _
  map_zero' := funext fun p => map_zero (c.stalk p).ring
  map_add' _ _ := funext fun p => map_add (c.stalk p).ring _ _

def map : B.M →* P.log.Raw where
  toFun m p := (c.stalk p).map m
  map_one' := funext fun p => map_one (c.stalk p).map
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).map _ _

lemma ring_apply (a : B.A) (p : X.pt) : c.ring a p = (c.stalk p).ring a := rfl
lemma map_apply (m : B.M) (p : X.pt) : c.map m p = (c.stalk p).map m := rfl

@[simp] lemma comm (m : B.M) : P.log.raw (c.map m) = c.ring (B.α m) :=
  funext fun p => (c.stalk p).comm m

def raw : B.Hom P.raw :=
  ⟨c.ring, c.map, c.comm⟩

@[simp] lemma pre_ring (u : A.Hom B) (a : A.A) :
    (c.pre u).ring a = c.ring (u.ring a) := rfl

@[simp] lemma pre_map (u : A.Hom B) (m : A.M) :
    (c.pre u).map m = c.map (u.map m) := rfl

@[simp] lemma post_ring (φ : P.Map Q f) (a : B.A) :
    (c.post φ).ring a = φ.ring.rawMap (c.ring a) := rfl

@[simp] lemma post_map (φ : P.Map Q f) (m : B.M) :
    (c.post φ).map m = φ.log.rawMap (c.map m) := rfl

lemma ext_raw {c d : Chart B P} (h : ∀ a, c.ring a = d.ring a)
    (h' : ∀ m, c.map m = d.map m) : c = d :=
  Chart.ext (funext fun p => PLRing.Hom.ext (RingHom.ext fun a => congrFun (h a) p)
    (MonoidHom.ext fun m => congrFun (h' m) p))

lemma ext_of_inj {c d : Chart B P} (hi : P.log.Injective)
    (h : ∀ a, c.ring a = d.ring a) : c = d :=
  ext_raw h (fun _ => hi.raw (by rw [comm, comm, h]))

/-- A chart as a morphism from the constant sheaf, over any geometry. -/
def toMapOver (g : Geom X Y) : (const Y B).Map P g where
  ring := {
    stalk p := (c.stalk p).ring
    good := by
      change (g.pullSheets (Sheets.const Y B.A)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_ring }
  log := {
    stalk p := (c.stalk p).log
    good := by
      change (g.pullSheets (Sheets.const Y B.M)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_from_const c.global_map }

abbrev toMap := c.toMapOver (.id X)

def const (X : Site) (B : PLRing) : Chart B (PLRingSh.const X B) where
  stalk _ := .id _
  global_ring a := Sheets.global_const X a
  global_map m := Sheets.global_const X m

def mapEquiv (g : Geom X Y) : Chart B P ≃ (PLRingSh.const Y B).Map P g where
  toFun c := c.toMapOver g
  invFun φ := (const Y B).post φ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Global sections as a chart. -/
def sectionsChart (P : PLRingSh X) : Chart P.sections P where
  stalk p := (P.log.eval (Sheets.const X Unit) p ()).bundle
  global_ring a := a.isGlobal
  global_map m := m.isGlobal

def sections : B.Hom P.sections where
  ring := {
    toFun a := Sheets.mkGlobal _ _ (c.global_ring a)
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (c.stalk p).ring)
    map_mul' _ _ := Sheets.Hom.ext (funext fun p =>
      funext fun _ => map_mul (c.stalk p).ring _ _)
    map_zero' := Sheets.Hom.ext (funext fun p => funext fun _ => map_zero (c.stalk p).ring)
    map_add' _ _ := Sheets.Hom.ext (funext fun p =>
      funext fun _ => map_add (c.stalk p).ring _ _) }
  log := {
    map := {
      toFun m := Sheets.mkGlobal _ _ (c.global_map m)
      map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (c.stalk p).map)
      map_mul' _ _ := Sheets.Hom.ext (funext fun p =>
        funext fun _ => map_mul (c.stalk p).map _ _) }
    comm _ := Sheets.Hom.ext (funext fun p => funext fun _ => (c.stalk p).comm _) }

def sectionsEquiv : Chart B P ≃ B.Hom P.sections where
  toFun := sections
  invFun := (sectionsChart P).pre
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {c : Chart B P} (hc : c.IsStrict)
variable {a : RingSh.Map f P.A Q.A}


include hc in
lemma IsStrict.map_ext (hq : Q.log.IsLog) {φ ψ : P.log.Map Q.log a}
    (he : ∀ m, φ.rawMap (c.map m) = ψ.rawMap (c.map m)) : φ = ψ :=
  PrelogSh.Map.ext (funext fun p => (hc (f p)).ext (hq p) (fun m => congrFun (he m) p))

def IsStrict.lift (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x) :
    P.log.Map Q.log a := by
  refine PrelogSh.Map.IsStrict.descOf (φ := c.toMap.log) hc hq a
    (d.toMapOver f).log (Geom.id_comp f).symm ?_
  intro s
  exact funext fun p => congrFun (e (s (f p))) p

@[simp] lemma IsStrict.lift_rawMap (hq : Q.log.IsLog) (d : Chart B Q)
    (a : RingSh.Map f P.A Q.A) (e : ∀ x, a.rawMap (c.ring x) = d.ring x)
    (m : B.M) :
    (hc.lift hq d a e).rawMap (c.map m) = d.map m := by
  change (hc.lift hq d a e).rawMap (c.toMap.log.rawMap (fun _ => m)) = _
  erw [IsStrict.lift, PrelogSh.Map.IsStrict.descOf_rawMap]
  rfl

end

end Chart

end PLRingSh

namespace LogSch

abbrev Chart (B : PLRing) (S : LogSch) := PLRingSh.Chart B S.PL

end LogSch

variable {S T U : LogSch}

namespace PLRingSh.Chart

section
variable {A : PLRing} {B : PLRing}

def pull (c : LogSch.Chart B T) (f : S ⟶ T) : LogSch.Chart B S :=
  c.post f.pl

@[simp] lemma pull_ring (c : LogSch.Chart B T) (f : S ⟶ T) (a : B.A) :
    (c.pull f).ring a = f.hom.rawMap (c.ring a) := rfl

@[simp] lemma pull_map (c : LogSch.Chart B T) (f : S ⟶ T) (m : B.M) :
    (c.pull f).map m = f.rawMap (c.map m) := rfl

lemma pull_stalk (c : LogSch.Chart B T) (f : S ⟶ T) (x : S.X) :
    (c.pull f).stalk x = (f.log.stalk x).bundle.comp (c.stalk (f.hom x)) := rfl

@[simp] lemma pull_id (c : LogSch.Chart B S) : c.pull (𝟙 S) = c :=
  ext_raw (by simp) (fun _ => rfl)

lemma pull_comp (c : LogSch.Chart B U) (f : S ⟶ T) (g : T ⟶ U) :
    c.pull (f ≫ g) = (c.pull g).pull f :=
  ext_raw (by simp) (fun _ => rfl)

lemma pre_pull (c : LogSch.Chart B T) (u : A.Hom B) (f : S ⟶ T) :
    (c.pre u).pull f = (c.pull f).pre u := rfl

lemma IsStrict.pull {c : LogSch.Chart B T} (hc : c.IsStrict)
    {f : S ⟶ T} (hf : f.IsStrict) : (c.pull f).IsStrict :=
  hc.post hf

lemma IsStrict.log_ext {c : LogSch.Chart B T} (hc : c.IsStrict)
    {f g : S ⟶ T} (h : f.hom = g.hom) (h' : c.pull f = c.pull g) : f = g := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, ψ⟩
  cases h
  have e : φ = ψ := hc.map_ext S.isLog (fun m => congrArg (fun d => d.map m) h')
  cases e
  rfl


end

universe u v
variable {A : PLRing.{0,u}} {B : PLRing.{0,v}}

/-- Underlying geometric morphism of a chart. -/
def geom (c : LogSch.Chart B S) : S.X ⟶ Sp B.A :=
  Scheme.Hom.ofSpCoord c.ring (fun a =>
    S.X.regOn_𝒪.mp ((c.global_ring a).regOn Set.univ))

@[simp] lemma spCoord_geom (c : LogSch.Chart B S) :
    c.geom.spCoord = c.ring :=
  Scheme.Hom.spCoord_ofSpCoord ..

@[simp] lemma geom_pull (c : LogSch.Chart B T) (f : S ⟶ T) :
    (c.pull f).geom = f.hom ≫ c.geom :=
  Scheme.Hom.ext_spCoord _ _ (by
    intro
    rw [spCoord_geom, pull_ring, Scheme.Hom.comp_spCoord, spCoord_geom])

@[simp] lemma geom_pre (c : LogSch.Chart B S) (u : A.Hom B) :
    (c.pre u).geom = c.geom ≫ Sp.map u.ring :=
  Scheme.Hom.ext_spCoord _ _ (by
    intro
    rw [spCoord_geom, pre_ring, Scheme.Hom.spCoord_comp_map, spCoord_geom])

variable {c : LogSch.Chart B T}

lemma ring_of_geom (d : LogSch.Chart B S) (f : S.X ⟶ T.X)
    (e : f ≫ c.geom = d.geom) (a : B.A) : f.rawMap (c.ring a) = d.ring a := by
  rw [← spCoord_geom, ← Scheme.Hom.comp_spCoord, e, spCoord_geom]

def IsStrict.liftLog (hc : c.IsStrict) (d : LogSch.Chart B S) (f : S.X ⟶ T.X)
    (e : f ≫ c.geom = d.geom) : S ⟶ T :=
  ⟨f, hc.lift S.isLog d f.map𝒪 (ring_of_geom d f e)⟩

@[simp] lemma IsStrict.liftLog_hom (hc : c.IsStrict) (d : LogSch.Chart B S)
    (f : S.X ⟶ T.X) (e) : (hc.liftLog d f e).hom = f := rfl

@[simp] lemma IsStrict.pull_liftLog (hc : c.IsStrict) (d : LogSch.Chart B S)
    (f : S.X ⟶ T.X) (e) : c.pull (hc.liftLog d f e) = d :=
  ext_raw (ring_of_geom d f e) (hc.lift_rawMap S.isLog d f.map𝒪 (ring_of_geom d f e))

/-- An affine chart: the scheme itself presents the affine log scheme of B. -/
structure IsAffine (c : LogSch.Chart B T) : Prop where
  strict : c.IsStrict
  iso : IsIso c.geom

namespace IsAffine

variable (hc : c.IsAffine)

include hc in
lemma hom_ext {f g : S ⟶ T} (h : c.pull f = c.pull g) : f = g := by
  have := hc.iso
  exact hc.strict.log_ext ((cancel_mono c.geom).mp (by rw [← geom_pull, h, geom_pull])) h

def lift (d : LogSch.Chart B S) : S ⟶ T :=
  letI := hc.iso
  hc.strict.liftLog d (d.geom ≫ inv c.geom) (by simp)

@[simp] lemma pull_lift (d : LogSch.Chart B S) : c.pull (hc.lift d) = d := by
  unfold lift; exact hc.strict.pull_liftLog ..

@[simp] lemma lift_pull (f : S ⟶ T) : hc.lift (c.pull f) = f :=
  hc.hom_ext (pull_lift ..)

def homEquiv (S : LogSch) : (S ⟶ T) ≃ LogSch.Chart B S where
  toFun := c.pull
  invFun := hc.lift
  left_inv := hc.lift_pull
  right_inv := hc.pull_lift

def uniqueIso {d : LogSch.Chart B S} (hd : d.IsAffine) : S ≅ T where
  hom := hc.lift d
  inv := hd.lift c
  hom_inv_id := hd.hom_ext (by simp [pull_comp])
  inv_hom_id := hc.hom_ext (by simp [pull_comp])

end IsAffine

end PLRingSh.Chart

namespace LogSch

variable (K : Type) [CommRing K]

/-- Structure map from constant ring on Spec. -/
def spRing : RingSh.Map (.id _) (.const _ K) (Sp K).𝒪 where
  stalk p := (Pi.evalRingHom (Sp K).Os p).comp Sp.raw
  good := by
    rw [Geom.pull_id]
    refine Sheets.map_from_const fun a U =>
      Sheets.RegOn.good (s := Sp.raw a) ?_
    exact fun x _ => (Sp.regAt_raw a x).to𝒪

variable (B : PLRing.{0,0})

/-- Affine log scheme attached to a pre-log ring. -/
@[implicit_reducible]
def affine : LogSch where
  X := Sp B.A
  log := (PrelogSh.const _ B.log).pull (spRing B.A)
  isLog := PrelogSh.pull_isLog _ _

@[implicit_reducible]
def affineChart : Chart B (affine B) :=
  (PLRingSh.Chart.const _ B).post
    ⟨spRing B.A, PrelogSh.pullMap (PrelogSh.const _ B.log) _⟩

lemma affineChart_ring : (affineChart B).ring = Sp.raw := rfl

@[simp] lemma affineChart_geom : (affineChart B).geom = 𝟙 (Sp B.A) := by
  refine Scheme.Hom.ext_spCoord _ _ ?_
  intro a
  rw [PLRingSh.Chart.spCoord_geom, Scheme.Hom.spCoord_def]
  exact (DFunLike.congr_fun (Scheme.Hom.id_rawMap (Sp B.A)) (Sp.raw a)).symm

lemma affineChart_isAffine : (affineChart B).IsAffine where
  strict := PrelogSh.pullMap_strict (PrelogSh.const _ B.log) (spRing B.A)
  iso := (affineChart_geom B).symm ▸ (inferInstance : IsIso (𝟙 (Sp B.A)))

def affineHom {B : PLRing.{0,0}} (c : Chart B S) : S ⟶ affine B :=
  (affineChart_isAffine B).strict.liftLog c c.geom
    (by rw [affineChart_geom]; exact Category.comp_id c.geom)

@[simp] lemma affineHom_hom {B : PLRing.{0,0}} (c : Chart B S) :
    (affineHom c).hom = c.geom := rfl

@[simp] lemma pull_affineHom (c : Chart B S) :
    (affineChart B).pull (affineHom c) = c :=
  (affineChart_isAffine B).strict.pull_liftLog ..

variable {B} {A C : PLRing.{0,0}}

/-- Morphism of affine log schemes induced by a map of pre-log rings. -/
def affineMap (φ : A.Hom B) : affine B ⟶ affine A :=
  (affineChart_isAffine A).strict.liftLog ((affineChart B).pre φ)
    (Sp.map φ.ring) (by
      rw [affineChart_geom, PLRingSh.Chart.geom_pre, affineChart_geom]
      exact (Category.comp_id (Sp.map φ.ring)).trans (Category.id_comp _).symm)

@[simp] lemma affineMap_hom (φ : A.Hom B) : (affineMap φ).hom = Sp.map φ.ring := rfl

@[simp] lemma pull_affineMap (φ : A.Hom B) :
    (affineChart A).pull (affineMap φ) = (affineChart B).pre φ :=
  (affineChart_isAffine A).strict.pull_liftLog ..

@[simp] lemma affineMap_id (A : PLRing.{0,0}) : affineMap (.id A) = 𝟙 _ :=
  (affineChart_isAffine A).hom_ext (by simp)

lemma affineMap_comp (ψ : B.Hom C) (φ : A.Hom B) :
    affineMap (ψ.comp φ) = affineMap ψ ≫ affineMap φ := by
  apply (affineChart_isAffine A).hom_ext
  rw [PLRingSh.Chart.pull_comp, pull_affineMap, pull_affineMap,
    PLRingSh.Chart.pre_pull, pull_affineMap, PLRingSh.Chart.pre_pre]

lemma _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.iff_pull
    {D : PLRing} {c : Chart D T} (hc : c.IsStrict) (f : S ⟶ T) :
    (c.pull f).IsStrict ↔ f.IsStrict :=
  ⟨fun h x => Prelog.Hom.IsStrict.of_comp (h x) (hc _), hc.pull⟩

lemma affineMap_strict (φ : A.Hom B) (h : φ.log.IsStrict) :
    (affineMap φ).IsStrict := by
  rw [← (affineChart_isAffine A).strict.iff_pull, pull_affineMap]
  exact (affineChart_isAffine B).strict.pre h

/-- Standard units-base chart given a morphism to Spec. -/
@[implicit_reducible]
def fromSp {K : Type} [CommRing K] (S : LogSch) (f : S.X ⟶ Sp K) :
    Chart (Prelog.units K).bundle S where
  stalk p := (Prelog.unitsHom (S.isLog p)
    ((Pi.evalRingHom S.X.Os p).comp f.spCoord)).bundle
  global_ring a U := Sheets.RegOn.good (s := f.spCoord a)
    (fun x _ => (f.regAt_spCoord a x).to𝒪)
  global_map m U := by
    let u (p) : (S.X.Os p)ˣ := Units.map ((Pi.evalRingHom S.X.Os p).comp f.spCoord) m
    exact S.isLog.good_unit (s := fun p _ => u p)
      (Sheets.RegOn.good (s := f.spCoord (Units.val m))
        (fun x _ => (f.regAt_spCoord (Units.val m) x).to𝒪))

@[simp] lemma fromSp_ring (f : S.X ⟶ Sp K) :
    (S.fromSp f).ring = f.spCoord := rfl

@[simp] lemma fromSp_geom (f : S.X ⟶ Sp K) : (S.fromSp f).geom = f :=
  Scheme.Hom.ext_spCoord _ _ (fun a => by rw [PLRingSh.Chart.spCoord_geom, fromSp_ring])

lemma fromSp_ext {c d : Chart (Prelog.units K).bundle S} (e : c.geom = d.geom) :
    c = d := by
  have h : c.ring = d.ring := by rw [← c.spCoord_geom, e, d.spCoord_geom]
  refine PLRingSh.Chart.ext_raw (DFunLike.congr_fun h) (fun m => funext fun x => ?_)
  apply (S.isLog x).inj
  · rw [c.map_apply]
    change IsUnit ((S.PL.stalk x).α ((c.stalk x).map m))
    rw [PLRing.Hom.comm]
    exact (Units.isUnit m).map _
  · exact congrFun ((c.comm m).trans (by rw [h, ← d.comm])) x

lemma pull_fromSp (f : T.X ⟶ Sp K) (g : S ⟶ T) :
    (T.fromSp f).pull g = S.fromSp (g.hom ≫ f) :=
  fromSp_ext K (by simp)

lemma pre_fromSp {L : Type} [CommRing L] (f : S.X ⟶ Sp K) (a : L →+* K) :
    (S.fromSp f).pre (Prelog.unitsMap a).bundle =
    S.fromSp (f ≫ Sp.map a) :=
  fromSp_ext L (by rw [PLRingSh.Chart.geom_pre, fromSp_geom, fromSp_geom])

@[implicit_reducible]
def unitsChart : Chart (Prelog.units K).bundle (units (Sp K)) :=
  (units (Sp K)).fromSp (𝟙 _)

@[simp] lemma unitsChart_geom : (unitsChart K).geom = 𝟙 (Sp K) := fromSp_geom ..

lemma unitsChart_isAffine : (unitsChart K).IsAffine where
  strict _x := .of_trivial _ (fun m => (Units.isUnit m).map _) (fun _ => Units.isUnit _)
  iso := (unitsChart_geom K).symm ▸ (inferInstance : IsIso (𝟙 (Sp K)))

end LogSch

namespace LogSch

lemma spRing_isLocalization (K : Type) [CommRing K] (p : PrimeSpectrum K) :
    let q : (Sp K : Scheme) := p
    letI : Algebra K ((Sp K).Os q) := (spRing K q).toAlgebra
    IsLocalization.AtPrime ((Sp K).Os q) p.asIdeal := by
  let q : (Sp K : Scheme) := p
  have e : (spRing K q : K →+* (Sp K).Os q) =
      ((Sp K).germOs ⊤ q trivial).comp Sp.global.toRingHom :=
    RingHom.ext fun a => Sp.raw_eq_germ a p
  dsimp only
  erw [e]
  exact StructureSheaf.IsLocalization.to_stalk K p

end LogSch

lemma PLRingSh.Chart.IsAffine.isLocalization {B : PLRing.{0,0}}
    {c : LogSch.Chart B S} (hc : c.IsAffine) (x : S.X) :
    letI := (c.stalk x).ring.toAlgebra
    let p : PrimeSpectrum B.A := c.geom x
    letI := p.isPrime
    IsLocalization.AtPrime (S.PL.stalk x).A p.asIdeal := by
  let p : PrimeSpectrum B.A := c.geom x
  let := p.isPrime
  have := hc.iso
  let : Algebra B.A (S.X.Os x) := (c.stalk x).ring.toAlgebra
  let : Algebra B.A ((Sp B.A).Os (c.geom x)) :=
    (LogSch.spRing B.A (c.geom x)).toAlgebra
  have : IsLocalization p.asIdeal.primeCompl
      ((Sp B.A).Os (c.geom x)) :=
    LogSch.spRing_isLocalization B.A p
  have e : Function.Bijective (c.geom.mapOs x) :=
    ConcreteCategory.bijective_of_isIso (c.geom.stalkMap x)
  refine IsLocalization.isLocalization_of_algEquiv _ (P := S.X.Os x)
      { RingEquiv.ofBijective (c.geom.mapOs x) e with commutes' := ?_ }
  intro a
  change c.geom.spCoord a x = c.ring a x
  rw [c.spCoord_geom]

end OAI.NumberTheory.Transcendence
