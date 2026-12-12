module
public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram

/-!
# Diagram coefficients in pre-log rings

`PLRingCoeffs`: a sheaf of pre-log rings over each component of the sites
diagram, contravariant. `Map` over a fixed geometric base (same index diagram).
`Hom` for identity base. Composition laws phrased via `Arrow` (total arrows).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.comp Geom.id

namespace PLRingSh

variable {S : Site} {T : Site} {U : Site} {V : Site}

/-- Vertical map. -/
abbrev Hom (A : PLRingSh S) (B : PLRingSh S) := Map A B (.id S)

/-- Arrow (geometric base bundled). -/
structure Arrow (A : PLRingSh S) (B : PLRingSh T) where
  base : Geom T S
  toMap : Map A B base

variable {f f' : Geom T S} {g : Geom U T}
variable {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U} {D : PLRingSh V}
variable {A' : PLRingSh S} {B' : PLRingSh T}

abbrev Arrow.stalk (u : A.Arrow B) := u.toMap.stalk

namespace Map

lemma ext_stalk {u v : Map A B f} (h : ∀ p, u.stalk p = v.stalk p) : u = v := by
  apply ext
  apply PLRing.Hom.ext
  · refine RingHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.ring (x (f p))) (h p)
  · refine MonoidHom.ext fun x => funext fun p => ?_
    exact congrArg (fun φ => φ.map (x (f p))) (h p)

def ofStalk (u : ∀ p, (A.stalk (f p)).Hom (B.stalk p))
    (h : (f.pullSheets A.A.sheets).Map B.A.sheets (fun p => (u p).ring))
    (k : (f.pullSheets A.log.sheets).Map B.log.sheets (fun p => (u p).map)) :
    Map A B f :=
  ⟨⟨fun p => (u p).ring, h⟩, ⟨fun p => (u p).log, k⟩⟩

lemma ofStalk_stalk (u : ∀ p, (A.stalk (f p)).Hom (B.stalk p)) (h k) :
    (ofStalk u h k).stalk = u := rfl

lemma congr_stalk {u v : Map A B f} (h : u = v) (p) : u.stalk p = v.stalk p :=
  h ▸ rfl

@[implicit_reducible]
def arrow (u : Map A B f) : A.Arrow B := ⟨_, u⟩

lemma arrow_base (u : Map A B f) : u.arrow.base = f := rfl

lemma arrow_stalk (u : Map A B f) (p) : u.arrow.stalk p = u.stalk p := rfl

lemma arrow_injective : Function.Injective (arrow : Map A B f → _) := by
  intro u v h; cases h; rfl

@[simp] lemma arrow_inj {u v : Map A B f} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma castBase_arrow (u : Map A B f) (e : f = f') :
    (u.castBase e).arrow = u.arrow := by cases e; rfl

lemma vertical_ring (u : A.Hom A') :
    A.A.sheets.Map A'.A.sheets (fun p => (u.stalk p).ring) := by
  have h := u.ring.good
  rw [Geom.pull_id] at h
  exact h

lemma vertical_log (u : A.Hom A') :
    A.log.sheets.Map A'.log.sheets (fun p => (u.stalk p).map) := by
  have h := u.log.good
  rw [Geom.pull_id] at h
  exact h

/-- Precomposition by a vertical map. -/
def pre (u : Map A B f) (v : A'.Hom A) : Map A' B f :=
  ofStalk (fun p => (u.stalk p).comp (v.stalk (f p)))
    (u.ring.good.comp (f.pull_map v.vertical_ring))
    (u.log.good.comp (f.pull_map v.vertical_log))

/-- Postcomposition by a vertical map. -/
def post (u : Map A B f) (v : B.Hom B') : Map A B' f :=
  ofStalk (fun p => (v.stalk p).comp (u.stalk p))
    (v.vertical_ring.comp u.ring.good)
    (v.vertical_log.comp u.log.good)

lemma id_stalk (A : PLRingSh S) (p) :
    (id A).stalk p = .id (A.stalk p) := rfl

lemma comp_stalk (v : Map B C g) (u : Map A B f) (p) :
    (v.comp u).stalk p = (v.stalk p).comp (u.stalk (g p)) := rfl

lemma pre_stalk (u : Map A B f) (v : A'.Hom A) (p) :
    (u.pre v).stalk p = (u.stalk p).comp (v.stalk (f p)) := rfl

lemma post_stalk (u : Map A B f) (v : B.Hom B') (p) :
    (u.post v).stalk p = (v.stalk p).comp (u.stalk p) := rfl

/-- Point map with prescribed first point. -/
def stalk' (u : Map A B f) (p) (q) (e : f p = q) : (A.stalk q).Hom (B.stalk p) :=
  e ▸ u.stalk p

@[simp] lemma stalk'_rfl (u : Map A B f) (p) : u.stalk' p _ rfl = u.stalk p := rfl

lemma congr_stalk' {u : Map A B f} {v : Map A B f'} (h : u.arrow = v.arrow)
    (p q) (e : f p = q) (e' : f' p = q) : u.stalk' p q e = v.stalk' p q e' := by
  cases h; rfl

lemma comp_stalk' (v : Map B C g) (u : Map A B f)
    (p q r) (e : g p = q) (e' : f q = r) :
    (v.comp u).stalk' p r ((congrArg f e).trans e') =
      (v.stalk' p q e).comp (u.stalk' q r e') := by
  subst q r; rfl

end Map

namespace Arrow

lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

lemma ext {u v : A.Arrow B} (e : u.base = v.base)
    (h : ∀ p, u.stalk p ≍ v.stalk p) : u = v := by
  cases u; cases v; cases e
  cases Map.ext_stalk (fun p => eq_of_heq (h p))
  rfl

lemma congr_stalk {u v : A.Arrow B} (h : u = v) (p) :
    u.stalk p ≍ v.stalk p := h ▸ .rfl

@[implicit_reducible]
def id (A : PLRingSh S) : A.Arrow A := (Map.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

lemma id_base : (id A).base = .id _ := rfl

lemma id_stalk (p) : (id A).stalk p = .id (A.stalk p) := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_stalk (v : B.Arrow C) (u : A.Arrow B) (p) :
    (v.comp u).stalk p = (v.stalk p).comp (u.stalk (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (u.base.comp_id) fun _ => .rfl

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (u.base.id_comp) fun _ => .rfl

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (u.base.comp_assoc v.base w.base).symm fun _ => .rfl

end Arrow

namespace Map

lemma arrow_ext {u : Map A B f} {v : Map A B f'} (e : f = f')
    (h : ∀ p, u.stalk p ≍ v.stalk p) : u.arrow = v.arrow :=
  Arrow.ext e h

lemma arrow_ext' {u : Map A B f} {v : Map A B f'} (e : f = f')
    (h : ∀ p q h h', u.stalk' p q h = v.stalk' p q h') : u.arrow = v.arrow := by
  subst f'
  exact congrArg arrow (ext_stalk (fun p => h p _ rfl rfl))

@[simp] lemma id_arrow (A : PLRingSh S) : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map B C g) (u : Map A B f) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map A B f) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext f.id_comp.symm fun _ => .rfl

@[simp] lemma post_arrow (u : Map A B f) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext f.comp_id.symm fun _ => .rfl

end Map


abbrev Arrow.raw (u : A.Arrow B) := u.toMap.raw

lemma Arrow.raw_ext {u v : A.Arrow B} (e : u.base = v.base) (h : u.raw = v.raw) : u = v := by
  cases u; cases v; cases e; cases Map.ext h; rfl

lemma Map.const_stalk {X : PLRing} {Y : PLRing} (f : Geom T S) (u : X.Hom Y) (p) :
    (const f u).stalk p = u := rfl

end PLRingSh

universe u v w
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure PLRingCoeffs (S : Sites.{u} J) where
  obj (i : J) : PLRingSh.{u, v, w} (S.obj i)
  move {i j : J} (f : i ⟶ j) : PLRingSh.Map (obj j) (obj i) (S.map f)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace PLRingCoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
@[ext] structure Map (f : T.Map S) (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : PLRingSh.Map (A.obj i) (B.obj i) (f.app i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow

abbrev Hom (A : PLRingCoeffs S) (B : PLRingCoeffs S) := Map (.id S) A B


/-- Total arrow. -/
@[ext] structure Arrow (A : PLRingCoeffs S) (B : PLRingCoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : PLRingCoeffs S} {A' : PLRingCoeffs S}
  {B : PLRingCoeffs T} {B' : PLRingCoeffs T}
  {C : PLRingCoeffs U} {D : PLRingCoeffs V}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

@[implicit_reducible]
def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg PLRingSh.Arrow.base (u.naturality g).symm

def toMap (u : A.Arrow B) : Map u.base A B where
  app i := (u.app i).toMap
  naturality g := u.naturality g

@[implicit_reducible]
def id (A : PLRingCoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by simp

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← PLRingSh.Arrow.comp_assoc, v.naturality, PLRingSh.Arrow.comp_assoc, u.naturality,
      ← PLRingSh.Arrow.comp_assoc]

lemma base_app (u : A.Arrow B) (i) : u.base.app i = (u.app i).base := rfl

lemma toMap_app (u : A.Arrow B) (i) : u.toMap.app i = (u.app i).toMap := rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma id_base : (id A).base = .id _ := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.comp_id _)

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (funext fun _ => PLRingSh.Arrow.comp_assoc ..)

end Arrow

namespace Map

@[implicit_reducible]
def arrow (u : Map f A B) : A.Arrow B where
  app i := (u.app i).arrow
  naturality g := u.naturality g

lemma arrow_base (u : Map f A B) : u.arrow.base = f := rfl

@[simp] lemma arrow_app (u : Map f A B) (i) :
    u.arrow.app i = (u.app i).arrow := rfl

lemma arrow_injective : Function.Injective (arrow : Map f A B → _) := by
  intro u v e
  exact Map.ext (funext fun i => PLRingSh.Map.arrow_injective
    (congrFun (congrArg Arrow.app e) i))

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

def id (A : PLRingCoeffs S) : A.Hom A := (Arrow.id A).toMap

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C :=
  (v.arrow.comp u.arrow).toMap

def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app i := (u.app i).pre (v.app i)
  naturality g := by
    erw [PLRingSh.Map.pre_arrow, PLRingSh.Map.pre_arrow]
    exact (u.arrow.comp v.arrow).naturality g

def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app i := (u.app i).post (v.app i)
  naturality g := by
    erw [PLRingSh.Map.post_arrow, PLRingSh.Map.post_arrow]
    exact (v.arrow.comp u.arrow).naturality g

lemma id_app (i) : (id A).app i = .id _ := rfl

lemma comp_app (v : Map g B C) (u : Map f A B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma pre_app (u : Map f A B) (v : A'.Hom A) (i) :
    (u.pre v).app i = (u.app i).pre (v.app i) := rfl

lemma post_app (u : Map f A B) (v : B.Hom B') (i) :
    (u.post v).app i = (u.app i).post (v.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (v : Map g B C) (u : Map f A B) :
    (v.comp u).arrow = v.arrow.comp u.arrow := rfl

@[simp] lemma pre_arrow (u : Map f A B) (v : A'.Hom A) :
    (u.pre v).arrow = u.arrow.comp v.arrow :=
  Arrow.ext (funext fun _ => PLRingSh.Map.pre_arrow ..)

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext (funext fun _ => PLRingSh.Map.post_arrow ..)

end Map

/-! ## Reindexing -/

@[implicit_reducible]
def reindex (A : PLRingCoeffs S) (F : I ⥤ J) : PLRingCoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

lemma reindex_obj (A : PLRingCoeffs S) (F : I ⥤ J) (i) :
    (A.reindex F).obj i = A.obj (F.obj i) := rfl

lemma reindex_move (A : PLRingCoeffs S) (F : I ⥤ J) {i j} (g : i ⟶ j) :
    (A.reindex F).move g = A.move (F.map g) := rfl

def preMap (A : PLRingCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    Map (S.preMap η) (A.reindex G) (A.reindex F) where
  app i := A.move (η.app i)
  naturality {i j} g := by
    change (A.move (F.map g)).arrow.comp (A.move (η.app j)).arrow =
      (A.move (η.app i)).arrow.comp (A.move (G.map g)).arrow
    rw [← A.move_comp, η.naturality, A.move_comp]

lemma preMap_app (A : PLRingCoeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.move (η.app i) := rfl

@[simp] lemma preMap_id (A : PLRingCoeffs S) (F : I ⥤ J) :
    (A.preMap (𝟙 F)).arrow = .id _ :=
  Arrow.ext (funext fun _ => A.move_id _)

lemma preMap_comp (A : PLRingCoeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (ε : G ⟶ H) :
    (A.preMap (η ≫ ε)).arrow = (A.preMap η).arrow.comp (A.preMap ε).arrow :=
  Arrow.ext (funext fun _ => A.move_comp ..)

@[implicit_reducible]
def Arrow.reindex (u : A.Arrow B) (F : I ⥤ J) : (A.reindex F).Arrow (B.reindex F) where
  app i := u.app (F.obj i)
  naturality g := u.naturality (F.map g)

lemma Arrow.reindex_app (u : A.Arrow B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Arrow.pre_naturality (u : A.Arrow B) {F G : I ⥤ J} (η : F ⟶ G) :
    (B.preMap η).arrow.comp (u.reindex G) =
      (u.reindex F).comp (A.preMap η).arrow :=
  Arrow.ext (funext fun i => u.naturality (η.app i))

def Map.reindex (u : Map f A B) (F : I ⥤ J) :
    Map (f.pre F) (A.reindex F) (B.reindex F) :=
  (u.arrow.reindex F).toMap

lemma Map.reindex_app (u : Map f A B) (F : I ⥤ J) (i) :
    (u.reindex F).app i = u.app (F.obj i) := rfl

lemma Map.reindex_arrow (u : Map f A B) (F : I ⥤ J) :
    (u.reindex F).arrow = u.arrow.reindex F := rfl


/-! ## Vertical maps -/

/-- Constructor phrasing compatibility pointwise (rather than as arrows). -/
def vertical (u : ∀ i, (A.obj i).Hom (A'.obj i))
    (h : ∀ {i j} (g : i ⟶ j) p,
      ((A'.move g).stalk p).comp ((u j).stalk (S.map g p)) =
      ((u i).stalk p).comp ((A.move g).stalk p)) : A.Hom A' where
  app := u
  naturality g := PLRingSh.Arrow.ext ((Sites.Map.id S).naturality g).symm fun p =>
    heq_of_eq (h g p)

lemma Map.comm (u : A.Hom A') {i j} (g : i ⟶ j) (p) :
    ((A'.move g).stalk p).comp ((u.app j).stalk (S.map g p)) =
    ((u.app i).stalk p).comp ((A.move g).stalk p) :=
  eq_of_heq (PLRingSh.Arrow.congr_stalk (u.naturality g) p)

/-- If paths differ only by pre- and post-composition by vertical arrows,
check equality on stalks without transporting. -/
lemma Map.vertical_square (u : A.Hom A') (v : B.Hom B') (i : Map f A B)
    (j : Map f A' B')
    (h : ∀ k p,
      ((v.app k).stalk p).comp ((i.app k).stalk p) =
      ((j.app k).stalk p).comp ((u.app k).stalk (f.app k p))) :
    v.arrow.comp i.arrow = j.arrow.comp u.arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow, Map.arrow_inj]
  exact Map.ext (funext fun k => PLRingSh.Map.ext_stalk (h k))


/-! ## Constant coefficients -/

@[implicit_reducible]
def const (S : Sites J) (X : PLRing) : PLRingCoeffs S where
  obj _ := .const _ X
  move _ := PLRingSh.Map.const _ (.id X)
  move_id i := PLRingSh.Arrow.ext (S.map_id i) fun _ => .rfl
  move_comp f g := PLRingSh.Arrow.ext (S.map_comp f g) fun _ => .rfl

lemma const_obj (S : Sites J) (X : PLRing) (i) : (const S X).obj i = .const _ X := rfl

lemma const_move (S : Sites J) (X : PLRing) {i j} (f : i ⟶ j) :
    (const S X).move f = PLRingSh.Map.const _ (.id X) := rfl

variable {X : PLRing} {Y : PLRing} {Z : PLRing}

def constMap (f : T.Map S) (u : X.Hom Y) : Map f (const S X) (const T Y) where
  app _ := PLRingSh.Map.const _ u
  naturality g := PLRingSh.Arrow.ext (f.naturality g).symm fun _ => .rfl

lemma constMap_app (f : T.Map S) (u : X.Hom Y) (i) :
    (constMap f u).app i = PLRingSh.Map.const _ u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : T.Map S) (g : U.Map T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

end PLRingCoeffs

end OAI.NumberTheory.Transcendence
