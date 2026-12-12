module
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart

/-!
# Prelog coefficients from diagrams

`LogSch.pls` and `LogFam.pls`: diagrams of PLRing sheaves.
Compatible charts. A diagram of families over a charted base
is itself compatibly charted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {J : Type*} [Category* J]
variable {I : Type*} [Category* I]

namespace LogSch

lemma id_pl (S : LogSch) :
    (𝟙 S : S ⟶ S).pl.arrow = .id _ := by
  refine PLRingSh.Arrow.raw_ext id_geom (PLRing.Hom.ext ?_ rfl)
  change (𝟙 S.X : S.X ⟶ S.X).rawMap = RingHom.id _
  simp

lemma comp_pl {S T U : LogSch} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).pl.arrow = f.pl.arrow.comp g.pl.arrow := by
  refine PLRingSh.Arrow.raw_ext (comp_geom f g) (PLRing.Hom.ext ?_ rfl)
  change (f.hom ≫ g.hom).rawMap = f.hom.rawMap.comp g.hom.rawMap
  ext1
  simp

@[implicit_reducible]
def sites (X : J ⥤ LogSch) : Sites J where
  obj i := (X.obj i).site
  map f := (X.map f).geom
  map_id _ := by rw [X.map_id, id_geom]
  map_comp _ _ := by rw [X.map_comp, comp_geom]

variable {X Y Z : J ⥤ LogSch}

@[implicit_reducible]
def sitesMap (η : X ⟶ Y) : (sites X).Map (sites Y) where
  app i := (η.app i).geom
  naturality {i j} f := by
    change (Y.map f).geom.comp (η.app i).geom =
      (η.app j).geom.comp (X.map f).geom
    rw [← comp_geom, ← η.naturality, comp_geom]

lemma sitesMap_app (η : X ⟶ Y) (i) :
    (sitesMap η).app i = (η.app i).geom := rfl

@[simp] lemma sitesMap_id : sitesMap (𝟙 X) = .id _ :=
  Sites.Map.ext (funext fun _ => id_geom)

lemma sitesMap_comp (η : X ⟶ Y) (ε : Y ⟶ Z) :
    sitesMap (η ≫ ε) = (sitesMap ε).comp (sitesMap η) :=
  Sites.Map.ext (funext fun _ => comp_geom ..)

@[implicit_reducible]
def pls (X : J ⥤ LogSch) : PLRingCoeffs (sites X) where
  obj i := (X.obj i).PL
  move f := (X.map f).pl
  move_id i := by
    change (X.map (𝟙 i)).pl.arrow = .id _
    rw [X.map_id, id_pl]
  move_comp f g := by
    change (X.map (f ≫ g)).pl.arrow = _
    rw [X.map_comp, comp_pl]

lemma pls_obj (i) : (pls X).obj i = (X.obj i).PL := rfl

lemma pls_move {i j} (f : i ⟶ j) : (pls X).move f = (X.map f).pl := rfl

def plsMap (η : X ⟶ Y) : PLRingCoeffs.Map (sitesMap η) (pls Y) (pls X) where
  app i := (η.app i).pl
  naturality {i j} f := by
    change (X.map f).pl.arrow.comp (η.app j).pl.arrow =
      (η.app i).pl.arrow.comp (Y.map f).pl.arrow
    rw [← comp_pl, η.naturality, comp_pl]

lemma plsMap_app (η : X ⟶ Y) (i) : (plsMap η).app i = (η.app i).pl := rfl

@[simp] lemma plsMap_id : (plsMap (𝟙 X)).arrow = .id _ :=
  PLRingCoeffs.Arrow.ext (funext fun _ => id_pl _)

lemma plsMap_comp (η : X ⟶ Y) (ε : Y ⟶ Z) :
    (plsMap (η ≫ ε)).arrow = (plsMap η).arrow.comp (plsMap ε).arrow :=
  PLRingCoeffs.Arrow.ext (funext fun _ => comp_pl ..)

lemma pls_reindex (F : I ⥤ J) :
    pls (F ⋙ X) = (pls X).reindex F := rfl

lemma sites_reindex (F : I ⥤ J) :
    sites (F ⋙ X) = (sites X).pre F := rfl

open Functor

lemma sitesMap_whiskerLeft (F : I ⥤ J) (η : X ⟶ Y) :
    sitesMap (whiskerLeft F η) = (sitesMap η).pre F := rfl

lemma plsMap_whiskerLeft (F : I ⥤ J) (η : X ⟶ Y) :
    plsMap (whiskerLeft F η) = (plsMap η).reindex F := rfl

lemma sitesMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    sitesMap (whiskerRight η X) = (sites X).preMap η := rfl

lemma plsMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    plsMap (whiskerRight η X) = (pls X).preMap η := rfl
end LogSch

namespace LogFam

variable {S T U : LogSch} {u : S ⟶ T} {v : T ⟶ U}
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

abbrev sites (X : J ⥤ LogFam S) := LogSch.sites (X ⋙ forget S)
abbrev pls (X : J ⥤ LogFam S) := LogSch.pls (X ⋙ forget S)

namespace DMap

@[implicit_reducible]
def sitesMap (η : DMap X Y u) : (sites X).Map (sites Y) := LogSch.sitesMap η.total

def plsMap (η : DMap X Y u) : PLRingCoeffs.Map η.sitesMap (pls Y) (pls X) :=
  LogSch.plsMap η.total

lemma sitesMap_app (η : DMap X Y u) (i) :
    η.sitesMap.app i = (η.app i).hom.geom := rfl

lemma plsMap_app (η : DMap X Y u) (i) :
    η.plsMap.app i = (η.app i).hom.pl := rfl

@[simp] lemma sitesMap_id : (ofHom (𝟙 X)).sitesMap = .id _ := LogSch.sitesMap_id

lemma sitesMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).sitesMap = ε.sitesMap.comp η.sitesMap :=
  LogSch.sitesMap_comp η.total ε.total

@[simp] lemma plsMap_id : (ofHom (𝟙 X)).plsMap.arrow = .id _ := LogSch.plsMap_id

lemma plsMap_comp (η : DMap X Y u) (ε : DMap Y Z v) :
    (ε.comp η).plsMap.arrow = η.plsMap.arrow.comp ε.plsMap.arrow :=
  LogSch.plsMap_comp η.total ε.total

@[simp] lemma sitesMap_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).sitesMap = η.sitesMap := rfl

@[simp] lemma plsMap_castBase (η : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (η.castBase e).plsMap.arrow = η.plsMap.arrow := rfl

lemma sitesMap_whisker (η : DMap X Y u) (F : I ⥤ J) :
    (η.whisker F).sitesMap = η.sitesMap.pre F := rfl

lemma plsMap_whisker (η : DMap X Y u) (F : I ⥤ J) :
    (η.whisker F).plsMap = η.plsMap.reindex F := rfl

lemma sitesMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    (ofHom (Functor.whiskerRight η X)).sitesMap = (sites X).preMap η := rfl

lemma plsMap_whiskerRight {F G : I ⥤ J} (η : F ⟶ G) :
    (ofHom (Functor.whiskerRight η X)).plsMap = (pls X).preMap η := rfl
end DMap
end LogFam

/-! ## Compatible charts -/

variable {B : PLRing} {A : PLRing} {C : PLRing}

lemma PLRingSh.Chart.post_congr
    {X : Site} {Y : Site} {f g : Geom Y X}
    {P : PLRingSh X} {Q : PLRingSh Y} (c : PLRingSh.Chart B P)
    {u : P.Map Q f} {v : P.Map Q g} (e : u.arrow = v.arrow) :
    c.post u = c.post v := by
  cases e; rfl

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J}

@[ext] structure Chart (B : PLRing) (P : PLRingCoeffs S) where
  app (i : J) : PLRingSh.Chart B (P.obj i)
  naturality {i j} (g : i ⟶ j) : (app j).post (P.move g) = app i

namespace Chart

attribute [local simp] naturality

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs U}
variable {f : T.Map S} {g : U.Map T}
variable (c : Chart B P)

lemma comm {i j} (g : i ⟶ j) (p) :
    ((P.move g).stalk p).comp ((c.app j).stalk (S.map g p)) = (c.app i).stalk p :=
  congrFun (congrArg PLRingSh.Chart.stalk (c.naturality g)) p

def pre (φ : A.Hom B) : Chart A P where
  app i := (c.app i).pre φ
  naturality _ := by rw [← PLRingSh.Chart.post_pre, naturality]

def post (u : Map f P Q) : Chart B Q where
  app i := (c.app i).post (u.app i)
  naturality {i j} g := by
    rw [← c.naturality g, PLRingSh.Chart.post_post, PLRingSh.Chart.post_post]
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
  naturality f := PLRingSh.Arrow.ext (g.naturality f).symm fun p =>
    heq_of_eq (c.comm f p)

abbrev toMap := c.toMapOver (.id S)

lemma toMapOver_app (g : S.Map T) (i) :
    (c.toMapOver g).app i = (c.app i).toMapOver (g.app i) := rfl

def const (S : Sites J) (B : PLRing) : Chart B (PLRingCoeffs.const S B) where
  app _ := .const _ B
  naturality _ := rfl

def mapEquiv (g : S.Map T) : Chart B P ≃ Map g (PLRingCoeffs.const T B) P where
  toFun c := c.toMapOver g
  invFun u := (const T B).post u
  left_inv _ := rfl
  right_inv _ := rfl

lemma square {d : Chart C Q} {u : Map f P Q} {φ : B.Hom C}
    (h : c.post u = d.pre φ) :
    u.arrow.comp c.toMap.arrow = d.toMap.arrow.comp (constMap f φ).arrow :=
  (Map.vertical_square c.toMap d.toMap (constMap f φ) u
    (fun i p => congrFun (congrArg PLRingSh.Chart.stalk
      (congrFun (congrArg Chart.app h.symm) i)) p)).symm

end Chart
end PLRingCoeffs

abbrev LogSch.DChart (B : PLRing) (X : J ⥤ LogSch) :=
  PLRingCoeffs.Chart B (pls X)

namespace PLRingCoeffs.Chart

variable {X Y Z : J ⥤ LogSch}

def pull (c : LogSch.DChart B Y) (η : X ⟶ Y) : LogSch.DChart B X := c.post (LogSch.plsMap η)

lemma pull_app (c : LogSch.DChart B Y) (η : X ⟶ Y) (i) :
    (c.pull η).app i = (c.app i).pull (η.app i) := rfl

@[simp] lemma pull_id (c : LogSch.DChart B X) : c.pull (𝟙 X) = c :=
  Chart.ext (funext fun i => (c.app i).pull_id)

lemma pull_comp (c : LogSch.DChart B Z) (η : X ⟶ Y) (ε : Y ⟶ Z) :
    c.pull (η ≫ ε) = (c.pull ε).pull η :=
  Chart.ext (funext fun i => (c.app i).pull_comp ..)

lemma pre_pull (c : LogSch.DChart B Y) (φ : A.Hom B) (η : X ⟶ Y) :
    (c.pre φ).pull η = (c.pull η).pre φ := rfl

end PLRingCoeffs.Chart

variable {S T : LogSch}

namespace PLRingSh.Chart

def fam (c : LogSch.Chart B S) (X : J ⥤ LogFam S) : PLRingCoeffs.Chart B (LogFam.pls X) where
  app i := c.pull (X.obj i).π
  naturality {i j} g := by
    change (c.pull (X.obj j).π).pull (X.map g).hom = _
    rw [← pull_comp, (X.map g).over]

variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {u : S ⟶ T}

lemma fam_app (c : LogSch.Chart B S) (i) :
    (c.fam X).app i = c.pull (X.obj i).π := rfl

lemma fam_post (c : LogSch.Chart B T) (η : LogFam.DMap X Y u) :
    (c.fam Y).post η.plsMap = (c.pull u).fam X :=
  PLRingCoeffs.Chart.ext (funext fun i => by
    change (c.pull (Y.obj i).π).pull (η.app i).hom = (c.pull u).pull (X.obj i).π
    rw [← pull_comp, (η.app i).w, pull_comp])

lemma pre_fam (c : LogSch.Chart B S) (φ : A.Hom B) :
    (c.pre φ).fam X = (c.fam X).pre φ := rfl

lemma fam_nat {c : LogSch.Chart B T} {d : LogSch.Chart C S}
    {φ : B.Hom C} (h : c.pull u = d.pre φ) (η : LogFam.DMap X Y u) :
    (c.fam Y).post η.plsMap = (d.fam X).pre φ := by rw [fam_post, h, pre_fam]

@[simp] lemma fam_ofHom {X' : J ⥤ LogFam S}
    (c : LogSch.Chart B S) (η : X ⟶ X') :
    (c.fam X').post (LogFam.DMap.ofHom η).plsMap = c.fam X := by
  rw [fam_post, pull_id]

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence
