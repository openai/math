module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Deep.Tray.PLRing
public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Quotient

/-!
# Further sheaf-of-pre-log-rings API

* Godement comonad, coalgebras
* descent along surjective maps
* stalkwise isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {f : Geom T S}

open Function
open Site (G)

namespace Site.G

@[implicit_reducible]
def pl (P : S.pt → PLRing) (p : S.pt) : PLRing :=
  (prelog (fun q => (P q).log) p).bundle

lemma pl_isLog (P : S.pt → PLRing) (h : ∀ q, (P q).log.IsLog) (p : S.pt) :
    (pl P p).log.IsLog :=
  prelog_isLog h p

def extractPL (P : S.pt → PLRing) (p : S.pt) : (pl P p).Hom (P p) :=
  (extractPrelog (fun q => (P q).log)).bundle

def dupPL (P : S.pt → PLRing) (p : S.pt) : (pl P p).Hom (pl (pl P) p) :=
  (dupPrelog (fun q => (P q).log)).bundle

variable {P : S.pt → PLRing} {Q : S.pt → PLRing} {R : S.pt → PLRing}

def mapPL (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) : (pl P p).Hom (pl Q p) :=
  (mapPrelog (fun q => (u q).log)).bundle

lemma pl_α (P : S.pt → PLRing) (p : S.pt) (m) :
    (pl P p).α m = map (fun q => (P q).α) m := rfl

lemma extractPL_ring (P : S.pt → PLRing) (p : S.pt) (x) :
    (extractPL P p).ring x = extract x := rfl

lemma dupPL_ring (P : S.pt → PLRing) (p : S.pt) (x) :
    (dupPL P p).ring x = dup x := rfl

lemma mapPL_ring (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) (x) :
    (mapPL u p).ring x = map (fun q => (u q).ring) x := rfl

lemma extractPL_map (P : S.pt → PLRing) (p : S.pt) (x) :
    (extractPL P p).map x = extract x := rfl

lemma dupPL_map (P : S.pt → PLRing) (p : S.pt) (x) :
    (dupPL P p).map x = dup x := rfl

lemma mapPL_map (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) (x) :
    (mapPL u p).map x = map (fun q => (u q).map) x := rfl

lemma mapPL_id (P : S.pt → PLRing) (p : S.pt) :
    mapPL (fun q => .id (P q)) p = .id _ :=
  PLRing.Hom.ext (RingHom.ext (map_id (A := fun q => (P q).A)))
    (MonoidHom.ext (map_id (A := fun q => (P q).M)))

lemma mapPL_comp (v : ∀ q, (Q q).Hom (R q)) (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) :
    (mapPL v p).comp (mapPL u p) = mapPL (fun q => (v q).comp (u q)) p :=
  PLRing.Hom.ext (RingHom.ext (map_map (fun q => (v q).ring) (fun q => (u q).ring)))
    (MonoidHom.ext (map_map (fun q => (v q).map) (fun q => (u q).map)))

lemma extractPL_mapPL (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) :
    (extractPL Q p).comp (mapPL u p) = (u p).comp (extractPL P p) :=
  PLRing.Hom.ext (RingHom.ext (extract_map (fun q => (u q).ring)))
    (MonoidHom.ext (extract_map (fun q => (u q).map)))

lemma dupPL_mapPL (u : ∀ q, (P q).Hom (Q q)) (p : S.pt) :
    (dupPL Q p).comp (mapPL u p) = (mapPL (mapPL u) p).comp (dupPL P p) :=
  PLRing.Hom.ext (RingHom.ext (dup_map (fun q => (u q).ring)))
    (MonoidHom.ext (dup_map (fun q => (u q).map)))

structure IsPLCoaction (u : ∀ q, (P q).Hom (pl P q)) : Prop where
  counit (p) : (extractPL P p).comp (u p) = .id _
  coassoc (p) : (dupPL P p).comp (u p) = (mapPL u p).comp (u p)

variable {u : ∀ q, (P q).Hom (pl P q)}

lemma IsPLCoaction.ring (h : IsPLCoaction u) :
    IsCoaction (A := fun q => (P q).A) (fun q => (u q).ring) :=
  ⟨fun p => PLRing.Hom.congr_ring (h.counit p), fun p => PLRing.Hom.congr_ring (h.coassoc p)⟩

lemma IsPLCoaction.map (h : IsPLCoaction u) :
    IsCoaction (A := fun q => (P q).M) (fun q => (u q).map) :=
  ⟨fun p => PLRing.Hom.congr_map (h.counit p), fun p => PLRing.Hom.congr_map (h.coassoc p)⟩

lemma isPLCoaction (h : IsCoaction (A := fun q => (P q).A) (fun q => (u q).ring))
    (k : IsCoaction (A := fun q => (P q).M) (fun q => (u q).map)) :
    IsPLCoaction u :=
  ⟨fun p => PLRing.Hom.ext (RingHom.ext (h.counit p)) (MonoidHom.ext (k.counit p)),
    fun p => PLRing.Hom.ext (RingHom.ext (h.coassoc p)) (MonoidHom.ext (k.coassoc p))⟩

lemma IsPLCoaction.desc (h : IsPLCoaction u) (f : ∀ q, (P q).Hom (Q q))
    (hr : ∀ q, Surjective (f q).ring) (hm : ∀ q, Surjective (f q).map)
    {v : ∀ q, (Q q).Hom (pl Q q)} (e : ∀ q, (v q).comp (f q) = (mapPL f q).comp (u q)) :
    IsPLCoaction v where
  counit p := by
    apply PLRing.Hom.cancel_right (hr p) (hm p)
    rw [PLRing.Hom.comp_assoc, e, ← PLRing.Hom.comp_assoc, extractPL_mapPL,
      PLRing.Hom.comp_assoc, h.counit, PLRing.Hom.comp_id, PLRing.Hom.id_comp]
  coassoc p := by
    apply PLRing.Hom.cancel_right (hr p) (hm p)
    rw [PLRing.Hom.comp_assoc, PLRing.Hom.comp_assoc, e, ← PLRing.Hom.comp_assoc, dupPL_mapPL,
      PLRing.Hom.comp_assoc, h.coassoc, ← PLRing.Hom.comp_assoc,
      ← PLRing.Hom.comp_assoc (mapPL v p), mapPL_comp, mapPL_comp]
    simp_rw [e]

end Site.G

namespace PLRingSh

section
variable (A : PLRingSh S)

def coact (p : S.pt) : (A.stalk p).Hom (G.pl A.stalk p) :=
  (A.log.coact p).bundle

lemma coact_ring (p) (x) : (A.coact p).ring x = A.A.sheets.coact p x := rfl

lemma coact_map (p) (m) : (A.coact p).map m = A.log.sheets.coact p m := rfl

lemma isCoaction : G.IsPLCoaction A.coact :=
  G.isPLCoaction A.A.sheets.isCoaction_coact A.log.sheets.isCoaction_coact

end

section
variable {P : S.pt → PLRing}

@[implicit_reducible]
def ofCoactEq (a : Sheets (fun q => (P q).A)) (m : Sheets (fun q => (P q).M))
    (u : ∀ q, (P q).Hom (G.pl P q))
    (h : a.coact = fun q x => (u q).ring x) (k : m.coact = fun q x => (u q).map x) :
    PLRingSh S := by
  have : a.Additive :=
    a.additive_of_coact_add (by rw [h]; exact fun q => map_add (u q).ring)
  have : a.HasMul := {
    one := by rw [Sheets.global_iff_coact, h]; exact fun q => map_one (u q).ring
    mul := by rw [Sheets.map₂_iff_coact, h]; exact fun q => map_mul (u q).ring
  }
  exact {
    A := {
      stalk q := (P q).A
      sheets := a
      good_zero := a.good_zero _
      good_one := a.good_one _
      good_add := Sheets.Good.add
      good_neg := Sheets.Good.neg
      good_mul := Sheets.Good.mul
    }
    log := {
      stalk q := (P q).log
      sheets := m
      hasMul := {
        one := by rw [Sheets.global_iff_coact, k]; exact fun q => map_one (u q).map
        mul := by rw [Sheets.map₂_iff_coact, k]; exact fun q => map_mul (u q).map
      }
      good := by
        change m.Map a _
        rw [Sheets.map_iff_coact, h, k]
        exact fun q x => ((u q).comm x).symm
    }
  }

@[implicit_reducible]
def ofCoalgebra (u : ∀ q, (P q).Hom (G.pl P q)) (h : G.IsPLCoaction u) : PLRingSh S :=
  ofCoactEq (.ofCoalgebra _ h.ring) (.ofCoalgebra _ h.map) u
    (Sheets.coact_ofCoalgebra ..) (Sheets.coact_ofCoalgebra ..)

lemma ofCoalgebra_stalk (u : ∀ q, (P q).Hom (G.pl P q)) (h : G.IsPLCoaction u) :
    (ofCoalgebra u h).stalk = P := rfl

lemma ofCoalgebra_coact (u : ∀ q, (P q).Hom (G.pl P q)) (h : G.IsPLCoaction u) (p) :
    (ofCoalgebra u h).coact p = u p :=
  PLRing.Hom.ext
    (RingHom.ext (congrFun (congrFun (Sheets.coact_ofCoalgebra _ h.ring) p)))
    (MonoidHom.ext (congrFun (congrFun (Sheets.coact_ofCoalgebra _ h.map) p)))

end

namespace Map

attribute [local implicit_reducible] Geom.id Geom.comp

variable {U : Site} {g : Geom U T}
variable {A : PLRingSh S} {A' : PLRingSh S}
variable {B : PLRingSh T} {B' : PLRingSh T} {C : PLRingSh U}

lemma coact_vertical (u : A.Hom A') (p) :
    (A'.coact p).comp (u.stalk p) =
      (G.mapPL (P := A.stalk) u.stalk p).comp (A.coact p) :=
  PLRing.Hom.ext (RingHom.ext (u.vertical_ring.coact p))
    (MonoidHom.ext (u.vertical_log.coact p))

def ofCoactVertical (u : ∀ q, (A.stalk q).Hom (A'.stalk q))
    (h : ∀ p, (A'.coact p).comp (u p) = (G.mapPL u p).comp (A.coact p)) :
    A.Hom A' :=
  .ofStalk u
    (by rw [Geom.pull_id, Sheets.map_iff_coact]; exact fun p => PLRing.Hom.congr_ring (h p))
    (by rw [Geom.pull_id, Sheets.map_iff_coact]; exact fun p => PLRing.Hom.congr_map (h p))

/-! ## Surjections -/

structure Onto (u : Map A B f) : Prop where
  ring (p) : Surjective (u.stalk p).ring
  map (p) : Surjective (u.stalk p).map

lemma id_onto : (id A).Onto := ⟨fun _ => surjective_id, fun _ => surjective_id⟩

lemma Onto.comp {u : Map A B f} {v : Map B C g}
    (k : v.Onto) (h : u.Onto) : (v.comp u).Onto :=
  ⟨fun p => (k.ring p).comp (h.ring _), fun p => (k.map p).comp (h.map _)⟩

section
variable {u : A.Hom A'} (h : u.Onto)
include h

def Onto.desc (v : Map A B f)
    (w : ∀ p, (A'.stalk (f p)).Hom (B.stalk p))
    (e : ∀ p, (w p).comp (u.stalk (f p)) = v.stalk p) : Map A' B f :=
  .ofStalk w
    ((f.pull_map u.vertical_ring).of_surjective (fun _ => h.ring _)
      (fun _ _ hs => (v.ring.good hs).congr (fun p _ => (PLRing.Hom.congr_ring (e p) _).symm)))
    ((f.pull_map u.vertical_log).of_surjective (fun _ => h.map _)
      (fun _ _ hs => (v.log.good hs).congr (fun p _ => (PLRing.Hom.congr_map (e p) _).symm)))

lemma Onto.cancel_pre {v w : Map A' B f} : v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => ext_stalk (fun p => PLRing.Hom.cancel_right
    (h.ring (f p)) (h.map (f p)) (congr_stalk e p)), fun e => e ▸ rfl⟩

lemma Onto.cancel_right {v w : A'.Arrow B} :
    v.comp u.arrow = w.comp u.arrow ↔ v = w := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [← Arrow.toMap_arrow v, ← Arrow.toMap_arrow w, ← pre_arrow, ← pre_arrow] at e
  have eb : v.base = w.base := by exact (congrArg (Arrow.base (A := A)) e)
  cases v; cases w; cases eb
  exact congrArg (Arrow.mk _) (h.cancel_pre.mp (arrow_injective e))

end

/-- Isomorphism on stalks. -/
def IsIso (u : Map A B f) : Prop := ∀ p, (u.stalk p).IsIso

lemma id_isIso : (id A).IsIso := fun _ => PLRing.Hom.id_isIso

lemma IsIso.comp {u : Map A B f} {v : Map B C g}
    (k : v.IsIso) (h : u.IsIso) : (v.comp u).IsIso :=
  fun p => (k p).comp (h (g p))

lemma IsIso.pre {u : Map A B f} {v : A'.Hom A}
    (h : u.IsIso) (k : v.IsIso) : (u.pre v).IsIso :=
  fun p => (h p).comp (k (f p))

lemma IsIso.post {u : Map A B f} {v : B.Hom B'}
    (h : u.IsIso) (k : v.IsIso) : (u.post v).IsIso :=
  fun p => (k p).comp (h p)

lemma IsIso.cancel_pre {u : A'.Hom A} (h : u.IsIso) {v w : Map A B f} :
    v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => ext_stalk fun p => (h (f p)).cancel_right.mp (congr_stalk e p), fun e => e ▸ rfl⟩

lemma IsIso.cancel_post {u : B.Hom B'} (h : u.IsIso) {v w : Map A B f} :
    v.post u = w.post u ↔ v = w :=
  ⟨fun e => ext_stalk fun p => (h p).cancel_left.mp (congr_stalk e p), fun e => e ▸ rfl⟩

lemma isIso {u : A.Hom A'} {v : A'.Hom A}
    (h : u.post v = id A) (k : v.post u = id A') : u.IsIso :=
  fun p => PLRing.Hom.isIso (g := v.stalk p) (congr_stalk h p) (congr_stalk k p)

lemma IsIso.onto {u : Map A B f} (h : u.IsIso) : u.Onto :=
  ⟨fun p => (h p).ring_bijective.surjective, fun p => (h p).map_bijective.surjective⟩
/-- Inverse of a vertical isomorphism. -/
def symm (u : A.Hom A') (h : u.IsIso) : A'.Hom A :=
  h.onto.desc (id A)
      (fun p => (u.stalk p).symm (h p)) (fun p => PLRing.Hom.symm_comp (h p))

variable {u : A.Hom A'} (h : u.IsIso)

lemma symm_stalk (p) : (u.symm h).stalk p = (u.stalk p).symm (h p) := rfl

lemma IsIso.symm : (u.symm h).IsIso := fun p => (h p).symm

lemma symm_post : (u.symm h).post u = id A' :=
  ext_stalk fun p => PLRing.Hom.comp_symm (h p)

lemma post_symm : u.post (u.symm h) = id A :=
  ext_stalk fun p => PLRing.Hom.symm_comp (h p)

lemma symm_comp_arrow : ((u.symm h).comp u).arrow = .id _ := by
  simpa using congrArg arrow (post_symm h)

lemma comp_symm_arrow : (u.comp (u.symm h)).arrow = .id _ := by
  simpa using congrArg arrow (symm_post h)

end Map
end PLRingSh

end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.PLRingCoeffs.Map

open CategoryTheory

variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J} {U : Sites J}
variable {f : T.Map S} {g : U.Map T}
variable {A : PLRingCoeffs S} {A' : PLRingCoeffs S}
  {B : PLRingCoeffs T} {B' : PLRingCoeffs T} {C : PLRingCoeffs U}

attribute [local implicit_reducible] Geom.id Sites.Map.id

lemma congr_app {u v : Map f A B} (h : u = v) (i) : u.app i = v.app i := h ▸ rfl

def Onto (u : Map f A B) : Prop := ∀ i, (u.app i).Onto

lemma id_onto : (id A).Onto := fun _ => PLRingSh.Map.id_onto

lemma Onto.comp {u : Map f A B} {v : Map g B C}
    (k : v.Onto) (h : u.Onto) : (v.comp u).Onto :=
  fun i => (k i).comp (h i)

section
variable {u : A.Hom A'} (h : u.Onto)
include h

lemma Onto.cancel_pre {v w : Map f A' B} : v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => Map.ext <| funext fun i => (h i).cancel_pre.mp (congr_app e i), fun e => e ▸ rfl⟩

lemma Onto.cancel_right {v w : A'.Arrow B} :
    v.comp u.arrow = w.comp u.arrow ↔ v = w :=
  ⟨fun e => Arrow.ext <| funext fun i =>
    (h i).cancel_right.mp (congrFun (congrArg Arrow.app e) i), fun e => e ▸ rfl⟩

/-- Descend a map through a vertical surjection by giving factorizations
at each node. -/
def Onto.desc (v : Map f A B)
    (w : ∀ i, (A'.obj i).Map (B.obj i) (f.app i))
    (e : ∀ i, (w i).pre (u.app i) = v.app i) :
    Map f A' B where
  app := w
  naturality {i j} g := by
    apply (h j).cancel_right.mp
    rw [PLRingSh.Arrow.comp_assoc, PLRingSh.Arrow.comp_assoc, u.naturality,
      ← PLRingSh.Map.pre_arrow, e, v.naturality, ← PLRingSh.Arrow.comp_assoc,
      ← PLRingSh.Map.pre_arrow, e]

end

/-- Isomorphism on stalks. -/
def IsIso (u : Map f A B) : Prop := ∀ i, (u.app i).IsIso

lemma id_isIso : (id A).IsIso := fun _ => PLRingSh.Map.id_isIso

lemma IsIso.comp {u : Map f A B} {v : Map g B C}
    (k : v.IsIso) (h : u.IsIso) : (v.comp u).IsIso :=
  fun i => (k i).comp (h i)

lemma IsIso.pre {u : Map f A B} {v : A'.Hom A}
    (h : u.IsIso) (k : v.IsIso) : (u.pre v).IsIso :=
  fun i => (h i).pre (k i)

lemma IsIso.post {u : Map f A B} {v : B.Hom B'}
    (h : u.IsIso) (k : v.IsIso) : (u.post v).IsIso :=
  fun i => (h i).post (k i)

lemma IsIso.cancel_pre {u : A'.Hom A} (h : u.IsIso) {v w : Map f A B} :
    v.pre u = w.pre u ↔ v = w :=
  ⟨fun e => Map.ext <| funext fun i => (h i).cancel_pre.mp (congr_app e i), fun e => e ▸ rfl⟩

lemma IsIso.cancel_post {u : B.Hom B'} (h : u.IsIso) {v w : Map f A B} :
    v.post u = w.post u ↔ v = w :=
  ⟨fun e => Map.ext <| funext fun i => (h i).cancel_post.mp (congr_app e i), fun e => e ▸ rfl⟩

lemma isIso {u : A.Hom A'} {v : A'.Hom A}
    (h : u.post v = id A) (k : v.post u = id A') : u.IsIso :=
  fun i => PLRingSh.Map.isIso (v := v.app i) (congr_app h i) (congr_app k i)

lemma IsIso.onto {u : Map f A B} (h : u.IsIso) : u.Onto := fun i => (h i).onto

/-- Inverse of a vertical isomorphism. -/
def symm (u : A.Hom A') (h : u.IsIso) : A'.Hom A :=
  h.onto.desc (id A) (fun i => (u.app i).symm (h i))
    (fun i => PLRingSh.Map.post_symm (h i))

variable {u : A.Hom A'} (h : u.IsIso)

lemma symm_app (i) : (u.symm h).app i = (u.app i).symm (h i) := rfl

lemma IsIso.symm : (u.symm h).IsIso := fun i => (h i).symm

lemma symm_post : (u.symm h).post u = id A' :=
  Map.ext <| funext fun i => PLRingSh.Map.symm_post (h i)

lemma post_symm : u.post (u.symm h) = id A :=
  Map.ext <| funext fun i => PLRingSh.Map.post_symm (h i)

lemma symm_comp_arrow : ((u.symm h).comp u).arrow = .id _ := by
  simpa using congrArg arrow (post_symm h)

lemma comp_symm_arrow : (u.comp (u.symm h)).arrow = .id _ := by
  simpa using congrArg arrow (symm_post h)

end OAI.NumberTheory.Transcendence.PLRingCoeffs.Map
