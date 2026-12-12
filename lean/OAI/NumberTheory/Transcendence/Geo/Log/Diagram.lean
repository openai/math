module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Cx

/-!
# Forms for diagrams

Over `P : PLRingCoeffs S`, `D : DiffCoeffs P` specifies differential
forms on each component compatible dot-to-dot. This yields
`D.cdga : CDGACoeffs S`, functorial for maps compatible with
differential forms (predicate `Allows`, checked componentwise, yielding
`.map`). Composition and identity hold also using the arrow API.

Everything reindexes strictly; `J` needn't be finite or even in the site's
universe. Thus one can work with all objects under consideration
and restrict for particular subdiagrams.

Also compatibility with scalar constants.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {U : Sites J}

structure DiffCoeffs (P : PLRingCoeffs S) where
  obj (i : J) : DiffSh (P.obj i).log
  move {i j : J} (f : i ⟶ j) : (obj j).Allows (obj i) (P.move f).log

namespace DiffSh.Allows

variable {X : Site} {Y : Site} {Z : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {D : DiffSh P.log} {E : DiffSh Q.log} {F : DiffSh R.log}
variable {f f' : Geom Y X} {g : Geom Z Y}
variable {φ : P.Map Q f} {φ' : P.Map Q f'} {ψ : Q.Map R g}

lemma map_congr (h : D.Allows E φ.log) (h' : D.Allows E φ'.log) (e : φ.arrow = φ'.arrow) :
    h.map.arrow = h'.map.arrow := by
  cases e
  rfl

lemma plComp (k : E.Allows F ψ.log) (h : D.Allows E φ.log) :
    D.Allows F (ψ.comp φ).log := k.comp h

lemma map_plComp (k : E.Allows F ψ.log) (h : D.Allows E φ.log) :
    (k.plComp h).map.arrow = k.map.arrow.comp h.map.arrow :=
  congrArg CDGASh.Map.arrow (k.map_comp h)

lemma plId (D : DiffSh P.log) : D.Allows D (PLRingSh.Map.id P).log := .id _

lemma map_plId : (plId D).map.arrow = .id _ :=
  congrArg CDGASh.Map.arrow map_id

end DiffSh.Allows

namespace DiffCoeffs

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {R : PLRingCoeffs U}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q} {F : DiffCoeffs R}
variable {f f' : T.Map S} {g : U.Map T}
variable {φ : PLRingCoeffs.Map f P Q} {φ' : PLRingCoeffs.Map f' P Q}
variable {ψ : PLRingCoeffs.Map g Q R}

abbrev cdga (D : DiffCoeffs P) : CDGACoeffs S where
  obj i := (D.obj i).cdga
  move f := (D.move f).map
  move_id i := ((D.move _).map_congr (.plId _) (P.move_id i)).trans DiffSh.Allows.map_plId
  move_comp f g := ((D.move _).map_congr (.plComp (D.move f) (D.move g))
    (P.move_comp f g)).trans (DiffSh.Allows.map_plComp _ _)

def Allows (D : DiffCoeffs P) (E : DiffCoeffs Q) (φ : PLRingCoeffs.Map f P Q) : Prop :=
  ∀ i, (D.obj i).Allows (E.obj i) (φ.app i).log

namespace Allows

lemma id (D : DiffCoeffs P) : D.Allows D (.id _) := fun _ => .id _

lemma comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  fun i => (k i).plComp (h i)

def map (h : D.Allows E φ) : CDGACoeffs.Map f D.cdga E.cdga where
  app i := (h i).map
  naturality {i j} g :=
    ((E.move g).map_plComp (h j)).symm.trans
      ((((E.move g).plComp (h j)).map_congr ((h i).plComp (D.move g)) (φ.naturality g)).trans
        ((h i).map_plComp (D.move g)))

lemma map_app (h : D.Allows E φ) (i) : h.map.app i = (h i).map := rfl

@[simp] lemma map_id : (id D).map = .id _ :=
  CDGACoeffs.Map.ext (funext fun i => DiffSh.Allows.map_id (D := D.obj i))

lemma map_comp (k : E.Allows F ψ) (h : D.Allows E φ) :
    (k.comp h).map = k.map.comp h.map :=
  CDGACoeffs.Map.ext (funext fun i => (k i).map_comp (h i))

lemma map_congr (h : D.Allows E φ) (h' : D.Allows E φ') (e : φ.arrow = φ'.arrow) :
    h.map.arrow = h'.map.arrow :=
  CDGACoeffs.Arrow.ext (funext fun i => (h i).map_congr (h' i)
    (congrFun (congrArg PLRingCoeffs.Arrow.app e) i))

lemma congr (h : D.Allows E φ) (e : φ.arrow = φ'.arrow) : D.Allows E φ' := by
  have t : f = f' := congrArg PLRingCoeffs.Arrow.base e
  cases t; cases PLRingCoeffs.Map.arrow_injective e; exact h

lemma comp_congr {g' : U.Map S} {χ : PLRingCoeffs.Map g' P R}
    (k : E.Allows F ψ) (h : D.Allows E φ) (l : D.Allows F χ)
    (e : ψ.arrow.comp φ.arrow = χ.arrow) :
    k.map.arrow.comp h.map.arrow = l.map.arrow := by
  rw [← CDGACoeffs.Map.comp_arrow, ← map_comp]
  exact (k.comp h).map_congr l e

lemma id_congr {i : S.Map S} {ι : PLRingCoeffs.Map i P P}
    (h : D.Allows D ι) (e : ι.arrow = .id _) : h.map.arrow = .id _ := by
  rw [h.map_congr (id D) e, map_id]
  rfl

end Allows

@[implicit_reducible]
def reindex (D : DiffCoeffs P) (G : I ⥤ J) : DiffCoeffs (P.reindex G) where
  obj i := D.obj (G.obj i)
  move g := D.move (G.map g)

lemma cdga_reindex (D : DiffCoeffs P) (G : I ⥤ J) :
    (D.reindex G).cdga = D.cdga.reindex G := rfl

lemma Allows.reindex (h : D.Allows E φ) (G : I ⥤ J) :
    (D.reindex G).Allows (E.reindex G) (φ.reindex G) := fun i => h (G.obj i)

lemma Allows.map_reindex (h : D.Allows E φ) (G : I ⥤ J) :
    (h.reindex G).map = h.map.reindex G := rfl

lemma preMap (D : DiffCoeffs P) {G H : I ⥤ J} (η : G ⟶ H) :
    (D.reindex H).Allows (D.reindex G) (P.preMap η) := fun i => D.move (η.app i)

lemma map_preMap (D : DiffCoeffs P) {G H : I ⥤ J} (η : G ⟶ H) :
    (D.preMap η).map = D.cdga.preMap η := rfl

@[implicit_reducible]
def join (D D' : DiffCoeffs P) : DiffCoeffs P where
  obj i := (D.obj i).join (D'.obj i)
  move f := (D.move f).join (D'.move f)

lemma Allows.join {D' : DiffCoeffs P} {E' : DiffCoeffs Q}
    (h : D.Allows E φ) (h' : D'.Allows E' φ) :
    (D.join D').Allows (E.join E') φ := fun i => (h i).join (h' i)

lemma join_left (D D' : DiffCoeffs P) : D.Allows (D.join D') (.id _) :=
  fun i => (D.obj i).join_left _

lemma join_right (D D' : DiffCoeffs P) : D'.Allows (D.join D') (.id _) :=
  fun i => (D.obj i).join_right _

lemma allows_join {D' : DiffCoeffs P} (h : D.Allows E φ) (h' : D'.Allows E φ) :
    (D.join D').Allows E φ :=
  fun i => DiffSh.allows_join (h i) (h' i)

end DiffCoeffs

/-! ## Relative complexes for diagrams -/

namespace DiffSh

section

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {P' : PLRingSh X'} {Q' : PLRingSh Y'}
variable {f : Geom Y X} {f' : Geom Y' X'} {g : Geom X' X} {g' : Geom Y' Y}
variable {φ : P.Map Q f} {φ' : P'.Map Q' f'} {u : P.Map P' g} {v : Q.Map Q' g'}

lemma allows_rel_square (e : v.arrow.comp φ.arrow = φ'.arrow.comp u.arrow) :
    (rel φ.log).Allows (rel φ'.log) v.log := by
  apply allows_rel
  · intro s
    have e : v.ring.rawMap (φ.ring.rawMap s) = φ'.ring.rawMap (u.ring.rawMap s) :=
      congrArg (fun ψ => ψ.raw.ring s) e
    rw [e]
    exact rel_const _ _
  · intro s
    have e : v.log.rawMap (φ.log.rawMap s) = φ'.log.rawMap (u.log.rawMap s) :=
      congrArg (fun ψ => ψ.raw.map s) e
    rw [e]
    exact rel_logConst _ _

end

end DiffSh

namespace DiffCoeffs

variable {V : Sites J}
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {P' : PLRingCoeffs U} {Q' : PLRingCoeffs V}
variable {f : T.Map S} {f' : V.Map U} {g : U.Map S} {g' : V.Map T}
variable {φ : PLRingCoeffs.Map f P Q} {φ' : PLRingCoeffs.Map f' P' Q'}
variable {u : PLRingCoeffs.Map g P P'} {v : PLRingCoeffs.Map g' Q Q'}

@[implicit_reducible]
def rel (φ : PLRingCoeffs.Map f P Q) : DiffCoeffs Q where
  obj i := DiffSh.rel (φ.app i).log
  move x := DiffSh.allows_rel_square (φ.naturality x)

lemma allows_rel_square (e : v.arrow.comp φ.arrow = φ'.arrow.comp u.arrow) :
    (rel φ).Allows (rel φ') v :=
  fun i => DiffSh.allows_rel_square (u := u.app i)
    (congrFun (congrArg PLRingCoeffs.Arrow.app e) i)

end DiffCoeffs

/-! ## Constants -/

variable {R R' : Type*} [CommRing R] [CommRing R']

namespace DiffSh

variable {X : Site} {Y : Site} {A : RingSh X} {B : RingSh Y}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {D : DiffSh P} {E : DiffSh Q}
variable {f : Geom Y X} {a : RingSh.Map f A B} {φ : P.Map Q a}
variable {σ : R →+* A.Sections} {τ : R' →+* B.Sections}

def Over.constMap (h : D.Over σ) : D.cdga.ConstMap R where
  app p := ((D.stalk p).base.toRingHom.comp
    ((A.eval (Sheets.const X Unit) p ()).comp σ)).codRestrict _ (fun r => show
      (D.stalk p).cdga.d ((D.stalk p).of (σ r p ())) = 0 by
        rw [Diff.d_of, Diff.Dx_eq_zero]; exact h r p)
  global r := D.map_of.global (σ r).isGlobal

@[simp] lemma Over.constMap_app_val (h : D.Over σ) (p r) :
    (h.constMap.app p r).val = (D.stalk p).base (σ r p ()) := rfl

lemma Allows.maps (h : D.Allows E φ)
    (hs : D.Over σ) (ht : E.Over τ) (g : R →+* R')
    (e : ∀ r, a.sections (σ r) = τ (g r)) :
    hs.constMap.Maps ht.constMap g h.map.arrow := by
  refine CDGASh.ConstMap.maps_iff.mpr fun p r => Subtype.ext ?_
  change (h p).map.f0 ((D.stalk _).base _) = (E.stalk p).base (τ (g r) p ())
  rw [Diff.Allows.map_base, ← e]
  rfl

lemma Over.pre (hs : D.Over σ) (g : R' →+* R) : D.Over (σ.comp g) :=
  fun r => hs (g r)

end DiffSh

abbrev PLRingCoeffs.HasScalars (P : PLRingCoeffs S)
    (σ : ∀ i, R →+* (P.obj i).A.Sections) : Prop :=
  ∀ {i j} (f : i ⟶ j) r, (P.move f).ring.sections (σ j r) = σ i r

namespace DiffCoeffs

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q}
variable {f : T.Map S} {φ : PLRingCoeffs.Map f P Q}
variable {σ : ∀ i, R →+* (P.obj i).A.Sections}
variable {τ : ∀ i, R' →+* (Q.obj i).A.Sections}

/-- The scalars act as constants. -/
structure Over (D : DiffCoeffs P) (σ : ∀ i, R →+* (P.obj i).A.Sections) : Prop where
  obj i : (D.obj i).Over (σ i)
  move : P.HasScalars σ

@[implicit_reducible]
def Over.constMap (h : D.Over σ) : D.cdga.ConstMap R where
  app i := (h.obj i).constMap
  naturality f := (D.move f).maps (h.obj _) (h.obj _) _ (h.move f)

lemma Allows.maps (h : D.Allows E φ)
    (hs : D.Over σ) (ht : E.Over τ) (g : R →+* R')
    (e : ∀ i r, (φ.app i).ring.sections (σ i r) = τ i (g r)) :
    hs.constMap.Maps ht.constMap g h.map.arrow :=
  CDGACoeffs.ConstMap.maps_iff.mpr fun i => (h i).maps (hs.obj i) (ht.obj i) _ (e i)

lemma Over.pre (hs : D.Over σ) (g : R' →+* R) : D.Over (fun i => (σ i).comp g) :=
  ⟨fun i => (hs.obj i).pre g, fun f r => hs.move f (g r)⟩

lemma post_hasScalars (hs : P.HasScalars σ) (φ : PLRingCoeffs.Map f P Q) :
    Q.HasScalars (fun i => (φ.app i).ring.sections.comp (σ i)) := by
  intro i j g r
  dsimp only [RingHom.comp_apply]
  rw [← hs g r]
  exact congrArg (fun ψ => ψ.toMap.ring.sections (σ j r)) (φ.naturality g)

lemma Allows.over (h : D.Allows E φ) (hs : D.Over σ) :
    E.Over (fun i => (φ.app i).ring.sections.comp (σ i)) :=
  ⟨fun i => (h i).over (hs.obj i), post_hasScalars hs.move φ⟩

lemma rel_over (hs : P.HasScalars σ) (φ : PLRingCoeffs.Map f P Q) :
    (rel φ).Over (fun i => (φ.app i).ring.sections.comp (σ i)) :=
  ⟨fun _ => DiffSh.rel_over _ _, post_hasScalars hs φ⟩

/-- Diagrams of forms relative to scalar constants. -/
@[implicit_reducible]
def over (P : PLRingCoeffs S) (σ : ∀ i, R →+* (P.obj i).A.Sections)
    (hs : P.HasScalars σ) : DiffCoeffs P where
  obj i := DiffSh.over _ (σ i)
  move {i j} f := DiffSh.allows_over (fun p r => by
    have e : (P.move f).ring p (σ j r _ ()) = σ i r p () :=
      congrArg (fun s => s p ()) (hs f r)
    rw [e]
    exact DiffSh.over_over _ (σ i) r p)

lemma over_over (hs : P.HasScalars σ) : (over P σ hs).Over σ :=
  ⟨fun _ => DiffSh.over_over _ _, hs⟩

lemma Over.reindex (h : D.Over σ) (G : I ⥤ J) :
    (D.reindex G).Over (fun i => σ (G.obj i)) :=
  ⟨fun _ => h.obj _, fun f => h.move (G.map f)⟩

lemma Over.constMap_reindex (h : D.Over σ) (G : I ⥤ J) :
    (h.reindex G).constMap = h.constMap.reindex G := rfl

end DiffCoeffs

end OAI.NumberTheory.Transcendence
