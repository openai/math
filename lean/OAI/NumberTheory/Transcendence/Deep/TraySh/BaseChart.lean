module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Residue
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PDBase

/-!
# Base charts

For a sheaf of trays, or a diagram, a `Chart` expresses a morphism from
a constant tray; just like `PLRingSh.Chart`.

In particular for a PD base `d : PDBase B`:

* `Valid` and `desc` for pre-log charts.
* Tray charts over d have an underlying `source` chart over B;
  also give a scalar action (`scal`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

universe u v

variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

/-! ## Charts -/

namespace TraySh

variable {X : Site} {Y : Site} {Z : Site}

@[ext]
structure Chart (B : Tray) (P : TraySh X) where
  stalk (p : X.pt) : B.Hom (P.stalk p)
  global_f (a : B) : P.sheets.Global (fun p => (stalk p).f a)
  global_map (m : B.log.M) : P.mon.Global (fun p => (stalk p).map m)

namespace Chart

variable {A : Tray} {B : Tray} {C : Tray}
variable {P : TraySh X} {Q : TraySh Y} {R : TraySh Z}
variable {f : Geom Y X} {g : Geom Z Y}

def pre (c : Chart B P) (u : A.Hom B) : Chart A P where
  stalk p := (c.stalk p).comp u
  global_f a := c.global_f (u.f a)
  global_map m := c.global_map (u.map m)

def post (c : Chart B P) (φ : Map f P Q) : Chart B Q where
  stalk p := (φ.app p).comp (c.stalk (f p))
  global_f a := φ.map.global (f.pull_global (c.global_f a))
  global_map m := φ.map_mon.global (f.pull_global (c.global_map m))

variable (c : Chart B P)

@[simp] lemma pre_stalk (u : A.Hom B) (p : X.pt) :
    (c.pre u).stalk p = (c.stalk p).comp u := rfl

@[simp] lemma post_stalk (φ : Map f P Q) (p : Y.pt) :
    (c.post φ).stalk p = (φ.app p).comp (c.stalk (f p)) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

lemma pre_pre (u : A.Hom B) (v : C.Hom A) :
    (c.pre u).pre v = c.pre (u.comp v) := rfl

lemma post_post (φ : Map f P Q) (ψ : Map g Q R) :
    (c.post φ).post ψ = c.post (ψ.comp φ) := rfl

lemma post_pre (φ : Map f P Q) (u : A.Hom B) :
    (c.post φ).pre u = (c.pre u).post φ := rfl

lemma post_castBase (φ : Map f P Q) {f' : Geom Y X} (e : f = f') :
    c.post (φ.castBase e) = c.post φ := by subst f'; rfl

lemma post_congr {f' : Geom Y X} {u : Map f P Q} {v : Map f' P Q} (e : u.arrow = v.arrow) :
    c.post u = c.post v := by cases e; rfl

def toMapOver (g : Geom X Y) : Map g (const Y B) P :=
  fromConst g c.stalk c.global_f c.global_map

abbrev toMap := c.toMapOver (.id X)

def const (X : Site) (B : Tray) : Chart B (TraySh.const X B) where
  stalk _ := .id _
  global_f a := Sheets.global_const X a
  global_map m := Sheets.global_const X m

def mapEquiv (g : Geom X Y) : Chart B P ≃ Map g (TraySh.const Y B) P where
  toFun c := c.toMapOver g
  invFun φ := (const Y B).post φ
  left_inv _ := rfl
  right_inv _ := rfl

lemma congr_stalk {c d : Chart B P} (h : c = d) (x) : c.stalk x = d.stalk x := h ▸ rfl

include c in
lemma safe {L} (h : B.Safe L) : P.Safe L := fun x => (c.stalk x).safe h

lemma square {d : Chart C Q} {u : Map f P Q} {φ : B.Hom C}
    (h : c.post u = d.pre φ) :
    u.arrow.comp c.toMap.arrow = d.toMap.arrow.comp (constMap f φ).arrow := by
  rw [← Map.pre_arrow, ← Map.post_arrow, Map.arrow_inj]
  exact Map.ext (congr_stalk h)

def src : PLRingSh.Chart B.src P.src where
  stalk x := (c.stalk x).src
  global_ring a := c.global_f a.val
  global_map m := c.global_map m

lemma src_stalk (x) : c.src.stalk x = (c.stalk x).src := rfl

lemma pre_src (φ : A.Hom B) : (c.pre φ).src = c.src.pre φ.src := rfl

lemma post_src (u : Map f P Q) : (c.post u).src = c.src.post u.src := rfl

def res : PLRingSh.Chart B.res P.res :=
  ((PLRingSh.Chart.const _ B.res).post (constResInv _ B)).post c.toMap.res

lemma res_stalk (x) : c.res.stalk x = (c.stalk x).res := rfl

lemma pre_res (φ : A.Hom B) : (c.pre φ).res = c.res.pre φ.res :=
  PLRingSh.Chart.ext (funext fun x => (c.stalk x).comp_res _)

lemma post_res (u : Map f P Q) : (c.post u).res = c.res.post u.res :=
  PLRingSh.Chart.ext (funext fun x => (u.app x).comp_res _)

lemma res_red : c.res.pre B.red = c.src.post P.red :=
  PLRingSh.Chart.ext (funext fun x => (c.stalk x).res_red)

end Chart
end TraySh

namespace TrayCoeffs

variable {A : Tray} {B : Tray} {C : Tray}
variable {S : Sites J} {T : Sites J} {U : Sites J}

@[ext] structure Chart (B : Tray) (P : TrayCoeffs S) where
  app (i : J) : TraySh.Chart B (P.obj i)
  naturality {i j} (g : i ⟶ j) : (app j).post (P.move g) = app i

namespace Chart

attribute [local simp] naturality

variable {P : TrayCoeffs S} {Q : TrayCoeffs T} {R : TrayCoeffs U}
variable {f : T.Map S} {g : U.Map T}
variable (c : Chart B P)

lemma comm {i j} (g : i ⟶ j) (p) :
    ((P.move g).app p).comp ((c.app j).stalk (S.map g p)) = (c.app i).stalk p :=
  congrFun (congrArg TraySh.Chart.stalk (c.naturality g)) p

def pre (φ : A.Hom B) : Chart A P where
  app i := (c.app i).pre φ
  naturality _ := by rw [← TraySh.Chart.post_pre, naturality]

def post (u : Map f P Q) : Chart B Q where
  app i := (c.app i).post (u.app i)
  naturality {i j} g := by
    rw [← c.naturality g, TraySh.Chart.post_post, TraySh.Chart.post_post]
    exact (c.app j).post_congr (u.naturality g)

def reindex (F : I ⥤ J) : Chart B (P.reindex F) where
  app i := c.app (F.obj i)
  naturality g := c.naturality (F.map g)

@[simp] lemma pre_app (φ : A.Hom B) (i) : (c.pre φ).app i = (c.app i).pre φ := rfl

@[simp] lemma post_app (u : Map f P Q) (i) :
    (c.post u).app i = (c.app i).post (u.app i) := rfl

lemma reindex_app (F : I ⥤ J) (i) : (c.reindex F).app i = c.app (F.obj i) := rfl

@[simp] lemma pre_id : c.pre (.id B) = c := rfl
@[simp] lemma post_id : c.post (.id P) = c := rfl

lemma pre_pre (φ : A.Hom B) (ψ : C.Hom A) :
    (c.pre φ).pre ψ = c.pre (φ.comp ψ) := rfl

lemma post_post (u : Map f P Q) (v : Map g Q R) :
    (c.post u).post v = c.post (v.comp u) := rfl

lemma post_pre (u : Map f P Q) (φ : A.Hom B) :
    (c.post u).pre φ = (c.pre φ).post u := rfl

lemma post_congr {f' : T.Map S} {u : Map f P Q} {v : Map f' P Q}
    (h : u.arrow = v.arrow) : c.post u = c.post v :=
  Chart.ext (funext fun i => (c.app i).post_congr (congrFun (congrArg Arrow.app h) i))

lemma reindex_preMap {F G : I ⥤ J} (η : F ⟶ G) :
    (c.reindex G).post (P.preMap η) = c.reindex F :=
  Chart.ext (funext fun i => c.naturality (η.app i))

def toMapOver (g : S.Map T) : Map g (const T B) P where
  app i := (c.app i).toMapOver _
  naturality f := TraySh.Arrow.ext (g.naturality f).symm fun p =>
    heq_of_eq (c.comm f p)

abbrev toMap := c.toMapOver (.id S)

lemma toMapOver_app (g : S.Map T) (i) :
    (c.toMapOver g).app i = (c.app i).toMapOver (g.app i) := rfl

def const (S : Sites J) (B : Tray) : Chart B (TrayCoeffs.const S B) where
  app _ := .const _ B
  naturality _ := rfl

def mapEquiv (g : S.Map T) : Chart B P ≃ Map g (TrayCoeffs.const T B) P where
  toFun c := c.toMapOver g
  invFun u := (const T B).post u
  left_inv _ := rfl
  right_inv _ := rfl

lemma square {d : Chart C Q} {u : Map f P Q} {φ : B.Hom C}
    (h : c.post u = d.pre φ) :
    u.arrow.comp c.toMap.arrow = d.toMap.arrow.comp (constMap f φ).arrow :=
  (Map.vertical_square c.toMap d.toMap (constMap f φ) u
    (fun i p => congrFun (congrArg TraySh.Chart.stalk
      (congrFun (congrArg Chart.app h.symm) i)) p)).symm

lemma congr_app {c d : Chart B P} (h : c = d) (x) : c.app x = d.app x := h ▸ rfl

include c in
lemma safe {L} (h : B.Safe L) : P.Safe L := fun x => (c.app x).safe h

def src : PLRingCoeffs.Chart B.src P.src where
  app x := (c.app x).src
  naturality g := congrArg TraySh.Chart.src (c.naturality g)

lemma src_app (x) : c.src.app x = (c.app x).src := rfl

lemma pre_src (φ : A.Hom B) : (c.pre φ).src = c.src.pre φ.src := rfl

lemma post_src (u : Map f P Q) : (c.post u).src = c.src.post u.src := rfl

def res : PLRingCoeffs.Chart B.res P.res :=
  ((PLRingCoeffs.Chart.const _ B.res).post (constResInv _ B)).post c.toMap.res

lemma res_app (x) : c.res.app x = (c.app x).res := rfl

lemma pre_res (φ : A.Hom B) : (c.pre φ).res = c.res.pre φ.res :=
  PLRingCoeffs.Chart.ext (funext fun x => (c.app x).pre_res _)

lemma post_res (u : Map f P Q) : (c.post u).res = c.res.post u.res :=
  PLRingCoeffs.Chart.ext (funext fun x => (c.app x).post_res _)

lemma res_red : c.res.pre B.red = c.src.post P.red :=
  PLRingCoeffs.Chart.ext (funext fun x => (c.app x).res_red)

lemma reindex_src (F : I ⥤ J) : (c.reindex F).src = c.src.reindex F := rfl

lemma reindex_res (F : I ⥤ J) : (c.reindex F).res = c.res.reindex F := rfl

end Chart
end TrayCoeffs

/-! ## Bases -/

variable {B : PLRing.{u, u}} {C : PLRing.{v, v}} {d : PDBase B} {e : PDBase C}

section

variable {S : Site} {T : Site} {f : Geom T S}
variable {P : PLRingSh S} {Q : PLRingSh T}
variable {D : TraySh S} {E : TraySh T}

namespace PLRingSh.Chart

lemma congr_stalk {B' : PLRing} {c c' : Chart B' P} (h : c = c') (x) :
    c.stalk x = c'.stalk x := h ▸ rfl

/-- Base compatibility: descends to a residue map, thus valid input for
the universal tray. -/
def Valid (c : Chart B P) (d : PDBase B) : Prop :=
  ∀ x, d.Valid (c.stalk x)

variable (c : Chart B P)

lemma valid_zero (d : PDBase B) (h : d.π = 0) : c.Valid d :=
  fun _ => d.valid_zero h _

lemma valid_fine (hb : B.log.IsLog) (hc : IsCancelMul B.M) :
    c.Valid (.fine B hb hc) := c.valid_zero _ rfl

lemma valid_basic {R : Type*} [CommRing R] (c : Chart (Prelog.units R).bundle P) :
    c.Valid (.basic R) := c.valid_zero _ rfl

lemma valid (d : PDBase B) (hp : P.log.IsLog)
    (h : ∀ p, (c.stalk p).ring d.π = 0) : c.Valid d :=
  fun x => d.valid (hp x) (h x)

variable {c} {c' : Chart C Q}

lemma Valid.post (hc : c.Valid d) (u : P.Map Q f) :
    (c.post u).Valid d := fun x => (hc (f x)).post (u.stalk x)

lemma Valid.pre (hc' : c'.Valid e) (φ : B.Hom C) (m : d.Map e φ) :
    (c'.pre φ).Valid d :=
  fun x => PDBase.Valid.pre φ m (hc' x)

variable (c)

/-- Descended chart. -/
def desc (d : PDBase B) (hc : c.Valid d) : Chart d.tray.res P where
  stalk p := d.desc _ (hc p)
  global_ring a := by
    obtain ⟨a, rfl⟩ := d.drop_surjective a
    exact fun _ => (c.global_ring a _).congr (fun p _ => (d.desc_drop_ring _ (hc p) a).symm)
  global_map m := by
    obtain ⟨m, rfl⟩ := d.drop_map_surjective m
    exact fun _ => (c.global_map m _).congr (fun p _ => (d.desc_drop_map _ (hc p) m).symm)

variable (hc : c.Valid d)

lemma desc_stalk (x) : (c.desc d hc).stalk x =
    d.desc (c.stalk x) (hc x) := rfl

lemma desc_drop : (c.desc d hc).pre d.drop = c :=
  Chart.ext (funext fun x => d.desc_drop _ (hc x))

lemma drop_ext {r s : Chart d.tray.res P}
    (h : r.pre d.drop = s.pre d.drop) : r = s :=
  Chart.ext (funext fun x => d.drop_ext (congr_stalk h x))

lemma desc_compat {c' : Chart B Q} (hc' : c'.Valid d) (u : P.Map Q f)
    (h : c.post u = c') :
    (c.desc d hc).post u = c'.desc d hc' := by
  apply drop_ext
  rw [post_pre, desc_drop, desc_drop, h]

lemma desc_nat (hc' : c'.Valid e) {u : P.Map Q f}
    {φ : B.Hom C} (m : d.Map e φ)
    (h : c.post u = c'.pre φ) :
    (c.desc d hc).post u = (c'.desc e hc').pre (d.trayMap e φ m).res := by
  apply drop_ext
  rw [post_pre, desc_drop, pre_pre, d.trayMap_res, ← pre_pre, desc_drop, h]

end PLRingSh.Chart

namespace TraySh.Chart

variable (b : Chart d.tray D) {b' : Chart e.tray E}

/-- Base chart to source. -/
def source : PLRingSh.Chart B D.src := b.src.pre d.src

lemma source_stalk (x) : b.source.stalk x =
    (b.stalk x).src.comp d.src := rfl

lemma post_source (u : Map f D E) :
    (b.post u).source = b.source.post u.src := rfl

lemma pre_source (b' : Chart e.tray E) (φ : B.Hom C) (m : d.Map e φ) :
    (b'.pre (d.trayMap e φ m)).source = b'.source.pre φ := rfl

lemma res_drop : b.res.pre d.drop = b.source.post D.red := by
  rw [source, PDBase.drop, ← PLRingSh.Chart.pre_pre, res_red, PLRingSh.Chart.post_pre]

lemma valid : (b.source.post D.red).Valid d := by
  rw [← res_drop]
  exact fun p => ⟨_, rfl⟩

lemma source_ext {b b' : Chart d.tray D} (h : b.source = b'.source) : b = b' :=
  Chart.ext (funext fun x => d.lift_ext
    (PLRingSh.Chart.congr_stalk h x))

lemma source_iff {u : Map f D E} {φ : B.Hom C} (m : d.Map e φ) :
    b.source.post u.src = b'.source.pre φ ↔ b.post u = b'.pre (d.trayMap e φ m) :=
  ⟨fun h => source_ext h, fun h => congrArg source h⟩

/-- Scalar map, inducing the action on complexes. -/
def scal : D.cdga.ConstMap B.A where
  app p := d.scal (b.stalk p)
  global x := b.global_f x

lemma scal_app (x) : b.scal.app x = d.scal (b.stalk x) := rfl

lemma post_scal (u : Map f D E) :
    (b.post u).scal = b.scal.post u.cdga.arrow := rfl

lemma pre_scal (b' : Chart e.tray E) (φ : B.Hom C) (m : d.Map e φ) :
    (b'.pre (d.trayMap e φ m)).scal = b'.scal.pre φ.ring := rfl

lemma scal_nat {u : Map f D E} {φ : B.Hom C} (m : d.Map e φ)
    (h : b.post u = b'.pre (d.trayMap e φ m)) :
    b.scal.Maps b'.scal φ.ring u.cdga.arrow :=
  congrArg scal h

lemma scal_source {u : Map f D E} {φ : B.Hom C}
    (h : b.source.post u.src = b'.source.pre φ) :
    b.scal.Maps b'.scal φ.ring u.cdga.arrow :=
  CDGASh.ConstMap.maps_iff.mpr fun x =>
    fun a => Subtype.ext (PLRing.Hom.congr_ring (PLRingSh.Chart.congr_stalk h x) a)

lemma scal_post {b' : Chart d.tray E} {u : Map f D E} (h : b.post u = b') :
    b.scal.Maps b'.scal (.id _) u.cdga.arrow := congrArg scal h

lemma desc_triangle (b : Chart d.tray E) {c : PLRingSh.Chart B P} (hc : c.Valid d)
    {u : P.Map E.res f}
    (h : c.post u = b.source.post E.red) :
    (c.desc d hc).post u = b.res := by
  apply PLRingSh.Chart.drop_ext
  rw [PLRingSh.Chart.post_pre, PLRingSh.Chart.desc_drop, h, res_drop]

end TraySh.Chart

namespace PLRingSh.Chart

variable (c : Chart B D.src)

/-- Can the chart be lifted to a chart of trays? -/
structure PDLiftable (c : Chart B D.src) (d : PDBase B) : Prop where
  map (p) : d.fil.Map (D.stalk p).toPDFil (c.stalk p).ring
  hd (p x) : (D.stalk p).d (GA.Piece.val ((c.stalk p).ring x)) = 0
  hl (p m) : (D.stalk p).dlog ((c.stalk p).map m) = 0

/-- Lift the chart to a chart of trays. -/
def pdLift (d : PDBase B) (h : c.PDLiftable d) : TraySh.Chart d.tray D where
  stalk p := d.lift (c.stalk p) (h.map p) (h.hd p) (h.hl p)
  global_f x := D.map_src.global (c.global_ring x)
  global_map := c.global_map

lemma pdLift_stalk (h : c.PDLiftable d) (x) :
    (c.pdLift d h).stalk x =
      d.lift (c.stalk x) (h.map x) (h.hd x) (h.hl x) := rfl

lemma pdLift_source (h : c.PDLiftable d) : (c.pdLift d h).source = c := rfl

end PLRingSh.Chart

lemma TraySh.Chart.source_liftable (b : TraySh.Chart d.tray D) :
    b.source.PDLiftable d where
  map p := d.lifted (b.stalk p)
  hd p x := (D.stalk p).mem_constants.mp (b.scal.app p x).property
  hl p m := ((b.stalk p).map_dlog m).symm.trans (map_zero _)

end

section

variable {S : Sites J} {T : Sites J} {f : T.Map S}
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {D : TrayCoeffs S} {E : TrayCoeffs T}

namespace PLRingCoeffs.Chart

lemma congr_app {B' : PLRing} {c c' : Chart B' P} (h : c = c') (x) :
    c.app x = c'.app x := h ▸ rfl

/-- Base compatibility: descends to a residue map, thus valid input for
the universal tray. -/
def Valid (c : Chart B P) (d : PDBase B) : Prop :=
  ∀ x, (c.app x).Valid d

variable (c : Chart B P)

lemma valid_zero (d : PDBase B) (h : d.π = 0) : c.Valid d :=
  fun i => (c.app i).valid_zero d h

lemma valid_fine (hb : B.log.IsLog) (hc : IsCancelMul B.M) :
    c.Valid (.fine B hb hc) := c.valid_zero _ rfl

lemma valid_basic {R : Type*} [CommRing R] (c : Chart (Prelog.units R).bundle P) :
    c.Valid (.basic R) := c.valid_zero _ rfl

lemma valid (d : PDBase B) (hp : ∀ i, (P.obj i).log.IsLog)
    (h : ∀ i p, ((c.app i).stalk p).ring d.π = 0) : c.Valid d :=
  fun x => (c.app x).valid d (hp x) (h x)

variable {c} {c' : Chart C Q}

lemma Valid.post (hc : c.Valid d) (u : Map f P Q) :
    (c.post u).Valid d := fun x => (hc x).post (u.app x)

lemma Valid.pre (hc' : c'.Valid e) (φ : B.Hom C) (m : d.Map e φ) :
    (c'.pre φ).Valid d :=
  fun x => (hc' x).pre φ m

lemma Valid.reindex (hc : c.Valid d) (F : I ⥤ J) :
    (c.reindex F).Valid d := fun i => hc (F.obj i)

variable (c)

/-- Descended chart. -/
def desc (d : PDBase B) (hc : c.Valid d) : Chart d.tray.res P where
  app i := (c.app i).desc d (hc i)
  naturality {i j} g := (c.app j).desc_compat (hc j) (hc i) _ (c.naturality g)

variable (hc : c.Valid d)

lemma desc_app (x) : (c.desc d hc).app x =
    (c.app x).desc d (hc x) := rfl

lemma desc_drop : (c.desc d hc).pre d.drop = c :=
  Chart.ext (funext fun x => (c.app x).desc_drop (hc x))

lemma drop_ext {r s : Chart d.tray.res P}
    (h : r.pre d.drop = s.pre d.drop) : r = s :=
  Chart.ext (funext fun x => PLRingSh.Chart.drop_ext (congr_app h x))

lemma desc_compat {c' : Chart B Q} (hc' : c'.Valid d) (u : Map f P Q)
    (h : c.post u = c') :
    (c.desc d hc).post u = c'.desc d hc' := by
  apply drop_ext
  rw [post_pre, desc_drop, desc_drop, h]

lemma desc_nat (hc' : c'.Valid e) {u : Map f P Q}
    {φ : B.Hom C} (m : d.Map e φ)
    (h : c.post u = c'.pre φ) :
    (c.desc d hc).post u = (c'.desc e hc').pre (d.trayMap e φ m).res := by
  apply drop_ext
  rw [post_pre, desc_drop, pre_pre, d.trayMap_res, ← pre_pre, desc_drop, h]

lemma reindex_desc (F : I ⥤ J) :
    (c.desc d hc).reindex F = (c.reindex F).desc d (hc.reindex F) := rfl

end PLRingCoeffs.Chart

namespace TrayCoeffs.Chart

variable (b : Chart d.tray D) {b' : Chart e.tray E}

/-- Base chart to source. -/
def source : PLRingCoeffs.Chart B D.src := b.src.pre d.src

lemma source_app (x) : b.source.app x =
    (b.app x).source := rfl

lemma post_source (u : Map f D E) :
    (b.post u).source = b.source.post u.src := rfl

lemma pre_source (b' : Chart e.tray E) (φ : B.Hom C) (m : d.Map e φ) :
    (b'.pre (d.trayMap e φ m)).source = b'.source.pre φ := rfl

lemma res_drop : b.res.pre d.drop = b.source.post D.red := by
  rw [source, PDBase.drop, ← PLRingCoeffs.Chart.pre_pre, res_red, PLRingCoeffs.Chart.post_pre]

lemma valid : (b.source.post D.red).Valid d := by
  rw [← res_drop]
  exact fun i p => ⟨_, rfl⟩

lemma source_ext {b b' : Chart d.tray D} (h : b.source = b'.source) : b = b' :=
  Chart.ext (funext fun x => TraySh.Chart.source_ext
    (PLRingCoeffs.Chart.congr_app h x))

lemma source_iff {u : Map f D E} {φ : B.Hom C} (m : d.Map e φ) :
    b.source.post u.src = b'.source.pre φ ↔ b.post u = b'.pre (d.trayMap e φ m) :=
  ⟨fun h => source_ext h, fun h => congrArg source h⟩

/-- Scalar map, inducing the action on complexes. -/
def scal : D.cdga.ConstMap B.A where
  app i := (b.app i).scal
  naturality {_ j} g := (b.app j).scal_nat d.map_id (b.naturality g)

lemma scal_app (x) : b.scal.app x = (b.app x).scal := rfl

lemma post_scal (u : Map f D E) :
    (b.post u).scal = b.scal.post u.cdga.arrow := rfl

lemma pre_scal (b' : Chart e.tray E) (φ : B.Hom C) (m : d.Map e φ) :
    (b'.pre (d.trayMap e φ m)).scal = b'.scal.pre φ.ring := rfl

lemma scal_nat {u : Map f D E} {φ : B.Hom C} (m : d.Map e φ)
    (h : b.post u = b'.pre (d.trayMap e φ m)) :
    b.scal.Maps b'.scal φ.ring u.cdga.arrow :=
  congrArg scal h

lemma scal_source {u : Map f D E} {φ : B.Hom C}
    (h : b.source.post u.src = b'.source.pre φ) :
    b.scal.Maps b'.scal φ.ring u.cdga.arrow :=
  CDGACoeffs.ConstMap.maps_iff.mpr fun x =>
    (b.app x).scal_source (PLRingCoeffs.Chart.congr_app h x)

lemma scal_post {b' : Chart d.tray E} {u : Map f D E} (h : b.post u = b') :
    b.scal.Maps b'.scal (.id _) u.cdga.arrow := congrArg scal h

lemma reindex_source (F : I ⥤ J) :
    (b.reindex F).source = b.source.reindex F := rfl

lemma reindex_scal (F : I ⥤ J) :
    (b.reindex F).scal = b.scal.reindex F := rfl

lemma desc_triangle (b : Chart d.tray E) {c : PLRingCoeffs.Chart B P} (hc : c.Valid d)
    {u : PLRingCoeffs.Map f P E.res}
    (h : c.post u = b.source.post E.red) :
    (c.desc d hc).post u = b.res := by
  apply PLRingCoeffs.Chart.drop_ext
  rw [PLRingCoeffs.Chart.post_pre, PLRingCoeffs.Chart.desc_drop, h, res_drop]

end TrayCoeffs.Chart

namespace PLRingCoeffs.Chart

variable (c : Chart B D.src)

/-- Can the chart be lifted to a chart of trays? -/
def PDLiftable (d : PDBase B) : Prop := ∀ i, (c.app i).PDLiftable d

/-- Lift the chart to a chart of trays. -/
def pdLift (d : PDBase B) (h : c.PDLiftable d) : TrayCoeffs.Chart d.tray D where
  app i := (c.app i).pdLift d (h i)
  naturality g := TraySh.Chart.source_ext (c.naturality g)

lemma pdLift_app (h : c.PDLiftable d) (x) :
    (c.pdLift d h).app x =
      (c.app x).pdLift d (h x) := rfl

lemma pdLift_source (h : c.PDLiftable d) : (c.pdLift d h).source = c := rfl

end PLRingCoeffs.Chart

lemma TrayCoeffs.Chart.source_liftable (b : TrayCoeffs.Chart d.tray D) :
    b.source.PDLiftable d :=
  fun i => (b.app i).source_liftable

end

end OAI.NumberTheory.Transcendence
