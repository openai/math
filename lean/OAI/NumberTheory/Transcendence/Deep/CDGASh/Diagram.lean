module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Defs
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram

/-!
# CDGA coefficients on diagrams

Over a diagram `S` of sites, a `CDGACoeffs S` consists of a sheaf
of CDGAs on each site and compatible (backwards) maps. The API
follows `Coeffs` on the one hand (coefficient complexes) and
`CDGASh` on the other (single site).

Again there are maps over fixed base and arrows bundling the base.
Compatibility equations are naturally phrased as equations of arrows,
so no transports are needed. E.g. `(g.comp f).arrow = ...`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v
variable {J : Type*} [Category* J] {I : Type*} [Category* I]

structure CDGACoeffs (S : Sites.{u} J) where
  obj (i : J) : CDGASh.{u, v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : CDGASh.Map (S.map f) (obj j) (obj i)
  move_id (i : J) : (move (𝟙 i)).arrow = .id _
  move_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    (move (f ≫ g)).arrow = (move f).arrow.comp (move g).arrow

namespace CDGACoeffs

variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

/-- Map over a fixed geometric base. -/
@[ext] structure Map (f : T.Map S) (A : CDGACoeffs S) (B : CDGACoeffs T) where
  app (i : J) : CDGASh.Map (f.app i) (A.obj i) (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j).arrow = (app i).arrow.comp (A.move g).arrow

abbrev Hom (A : CDGACoeffs S) (B : CDGACoeffs S) := Map (.id S) A B


/-- Total arrow. -/
@[ext] structure Arrow (A : CDGACoeffs S) (B : CDGACoeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j} (g : i ⟶ j) :
    (B.move g).arrow.comp (app j) = (app i).comp (A.move g).arrow

variable {A : CDGACoeffs S} {A' : CDGACoeffs S}
  {B : CDGACoeffs T} {B' : CDGACoeffs T}
  {C : CDGACoeffs U} {D : CDGACoeffs V}
variable {f : T.Map S} {g : U.Map T}

namespace Arrow

@[implicit_reducible]
def base (u : A.Arrow B) : T.Map S where
  app i := (u.app i).base
  naturality g := congrArg CDGASh.Arrow.base (u.naturality g).symm

def toMap (u : A.Arrow B) : Map u.base A B where
  app i := (u.app i).toMap
  naturality g := u.naturality g

@[implicit_reducible]
def id (A : CDGACoeffs S) : A.Arrow A where
  app _ := .id _
  naturality _ := by simp

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  app i := (v.app i).comp (u.app i)
  naturality g := by
    rw [← CDGASh.Arrow.comp_assoc, v.naturality, CDGASh.Arrow.comp_assoc, u.naturality,
      ← CDGASh.Arrow.comp_assoc]

lemma base_app (u : A.Arrow B) (i) : u.base.app i = (u.app i).base := rfl

lemma toMap_app (u : A.Arrow B) (i) : u.toMap.app i = (u.app i).toMap := rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (i) :
    (v.comp u).app i = (v.app i).comp (u.app i) := rfl

lemma id_base : (id A).base = .id _ := rfl

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.id_comp _)

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.comp_id _)

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  Arrow.ext (funext fun _ => CDGASh.Arrow.comp_assoc ..)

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
  exact Map.ext (funext fun i => CDGASh.Map.arrow_injective
    (congrFun (congrArg Arrow.app e) i))

@[simp] lemma arrow_inj {u v : Map f A B} : u.arrow = v.arrow ↔ u = v :=
  arrow_injective.eq_iff

@[simp] lemma toMap_arrow (u : A.Arrow B) : u.toMap.arrow = u := rfl

def id (A : CDGACoeffs S) : A.Hom A := (Arrow.id A).toMap

def comp (v : Map g B C) (u : Map f A B) : Map (f.comp g) A C :=
  (v.arrow.comp u.arrow).toMap

def pre (u : Map f A B) (v : A'.Hom A) : Map f A' B where
  app i := (u.app i).pre (v.app i)
  naturality g := by
    erw [CDGASh.Map.pre_arrow, CDGASh.Map.pre_arrow]
    exact (u.arrow.comp v.arrow).naturality g

def post (u : Map f A B) (v : B.Hom B') : Map f A B' where
  app i := (u.app i).post (v.app i)
  naturality g := by
    erw [CDGASh.Map.post_arrow, CDGASh.Map.post_arrow]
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
  Arrow.ext (funext fun _ => CDGASh.Map.pre_arrow ..)

@[simp] lemma post_arrow (u : Map f A B) (v : B.Hom B') :
    (u.post v).arrow = v.arrow.comp u.arrow :=
  Arrow.ext (funext fun _ => CDGASh.Map.post_arrow ..)

end Map

/-! ## Reindexing -/

@[implicit_reducible]
def reindex (A : CDGACoeffs S) (F : I ⥤ J) : CDGACoeffs (S.pre F) where
  obj i := A.obj (F.obj i)
  move g := A.move (F.map g)
  move_id i := by
    change (A.move (F.map (𝟙 i))).arrow = .id _
    rw [F.map_id, A.move_id]
  move_comp f g := by
    change (A.move (F.map (f ≫ g))).arrow = _
    rw [F.map_comp, A.move_comp]

lemma reindex_obj (A : CDGACoeffs S) (F : I ⥤ J) (i) :
    (A.reindex F).obj i = A.obj (F.obj i) := rfl

lemma reindex_move (A : CDGACoeffs S) (F : I ⥤ J) {i j} (g : i ⟶ j) :
    (A.reindex F).move g = A.move (F.map g) := rfl

def preMap (A : CDGACoeffs S) {F G : I ⥤ J} (η : F ⟶ G) :
    Map (S.preMap η) (A.reindex G) (A.reindex F) where
  app i := A.move (η.app i)
  naturality {i j} g := by
    change (A.move (F.map g)).arrow.comp (A.move (η.app j)).arrow =
      (A.move (η.app i)).arrow.comp (A.move (G.map g)).arrow
    rw [← A.move_comp, η.naturality, A.move_comp]

lemma preMap_app (A : CDGACoeffs S) {F G : I ⥤ J} (η : F ⟶ G) (i) :
    (A.preMap η).app i = A.move (η.app i) := rfl

@[simp] lemma preMap_id (A : CDGACoeffs S) (F : I ⥤ J) :
    (A.preMap (𝟙 F)).arrow = .id _ :=
  Arrow.ext (funext fun _ => A.move_id _)

lemma preMap_comp (A : CDGACoeffs S) {F G H : I ⥤ J} (η : F ⟶ G) (ε : G ⟶ H) :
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
      ((A'.move g).app p).comp ((u j).app (S.map g p)) =
      ((u i).app p).comp ((A.move g).app p)) : A.Hom A' where
  app := u
  naturality g := CDGASh.Arrow.ext ((Sites.Map.id S).naturality g).symm fun p =>
    heq_of_eq (h g p)

lemma Map.comm (u : A.Hom A') {i j} (g : i ⟶ j) (p) :
    ((A'.move g).app p).comp ((u.app j).app (S.map g p)) =
    ((u.app i).app p).comp ((A.move g).app p) :=
  eq_of_heq (CDGASh.Arrow.congr_app (u.naturality g) p)

/-- If paths differ only by pre- and post-composition by vertical arrows,
check equality on stalks without transporting. -/
lemma Map.vertical_square (u : A.Hom A') (v : B.Hom B') (i : Map f A B)
    (j : Map f A' B')
    (h : ∀ k p,
      ((v.app k).app p).comp ((i.app k).app p) =
      ((j.app k).app p).comp ((u.app k).app (f.app k p))) :
    v.arrow.comp i.arrow = j.arrow.comp u.arrow := by
  rw [← Map.post_arrow, ← Map.pre_arrow, Map.arrow_inj]
  exact Map.ext (funext fun k => CDGASh.Map.ext (h k))

/-! ## Constant coefficients -/

@[implicit_reducible]
def const (S : Sites J) (X : CDGA) : CDGACoeffs S where
  obj _ := .const _ X
  move _ := CDGASh.constMap _ (.id X)
  move_id i := CDGASh.Arrow.ext (S.map_id i) fun _ => .rfl
  move_comp f g := CDGASh.Arrow.ext (S.map_comp f g) fun _ => .rfl

lemma const_obj (S : Sites J) (X : CDGA) (i) : (const S X).obj i = .const _ X := rfl

lemma const_move (S : Sites J) (X : CDGA) {i j} (f : i ⟶ j) :
    (const S X).move f = CDGASh.constMap _ (.id X) := rfl

variable {X : CDGA} {Y : CDGA} {Z : CDGA}

def constMap (f : T.Map S) (u : X.Hom Y) : Map f (const S X) (const T Y) where
  app _ := CDGASh.constMap _ u
  naturality g := CDGASh.Arrow.ext (f.naturality g).symm fun _ => .rfl

lemma constMap_app (f : T.Map S) (u : X.Hom Y) (i) :
    (constMap f u).app i = CDGASh.constMap _ u := rfl

@[simp] lemma constMap_id : constMap (.id S) (.id X) = .id _ := rfl

lemma constMap_comp (f : T.Map S) (g : U.Map T) (v : Y.Hom Z) (u : X.Hom Y) :
    constMap (f.comp g) (v.comp u) = (constMap g v).comp (constMap f u) := rfl

end CDGACoeffs

end OAI.NumberTheory.Transcendence
