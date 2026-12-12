module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Residue

/-!
# Compatibility of germs comonad with tray residue

The canonical isomorphism `G.trayResMap` commutes with comonad
operations, also across sites.

Also bundles the residue constraints used to construct coactions and
check their axioms; see `G.ResConstraint`, `TraySh.ofResConstraint` and
`TraySh.res_coact_over`. Besides the maps on tray sources and residues,
provides `G.overPL` for functoriality across sites.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S T : Site}

namespace Site.G

section Cross

variable (f : Geom T S)
variable {P P' : S.pt → PLRing} {Q Q' : T.pt → PLRing}
variable (u : ∀ q, (P (f q)).Hom (Q q)) (p : T.pt)

/-- A map of log stalks over a geometric morphism is functorial on germs. -/
def overPL : (pl P (f p)).Hom (pl Q p) where
  ring := f.gOverRingHom (fun q => (u q).ring)
  log := {
    map := f.gOverMulHom (fun q => (u q).map)
    comm := fun x => by
      change map (fun q => (Q q).α) (f.gOver _ x) =
        f.gOver (fun q => (u q).ring) (map (fun q => (P q).α) x)
      rw [Geom.map_gOver, Geom.gOver_map]
      simp only [PLRing.Hom.comm]
  }

lemma overPL_ring (x) :
    (overPL f u p).ring x = f.gOver (fun q => (u q).ring) x := rfl

lemma overPL_map (x) :
    (overPL f u p).map x = f.gOver (fun q => (u q).map) x := rfl

lemma extractPL_overPL :
    (extractPL Q p).comp (overPL f u p) = (u p).comp (extractPL P (f p)) :=
  PLRing.Hom.ext
    (RingHom.ext (f.extract_gOver _))
    (MonoidHom.ext (f.extract_gOver _))

lemma dupPL_overPL :
    (dupPL Q p).comp (overPL f u p) =
      (overPL f (overPL f u) p).comp (dupPL P (f p)) :=
  PLRing.Hom.ext (RingHom.ext (f.dup_gOver _)) (MonoidHom.ext (f.dup_gOver _))

lemma overPL_mapPL (v : ∀ q, (P' q).Hom (P q)) :
    (overPL f u p).comp (mapPL v (f p)) =
      overPL f (fun q => (u q).comp (v (f q))) p :=
  PLRing.Hom.ext
    (RingHom.ext (f.gOver_map (A := fun q => (P q).A) _ _))
    (MonoidHom.ext (f.gOver_map (A := fun q => (P q).M) _ _))

lemma mapPL_overPL (v : ∀ q, (Q q).Hom (Q' q)) :
    (mapPL v p).comp (overPL f u p) =
      overPL f (fun q => (v q).comp (u q)) p :=
  PLRing.Hom.ext (RingHom.ext (f.map_gOver _ _)) (MonoidHom.ext (f.map_gOver _ _))

lemma overPL_id (v : ∀ q, (P q).Hom (P' q)) (p) :
    overPL (.id S) v p = mapPL v p :=
  PLRing.Hom.ext (RingHom.ext (Geom.id_gOver _ p)) (MonoidHom.ext (Geom.id_gOver _ p))

lemma overPL_comp {U : Site} {R : U.pt → PLRing}
    (g : Geom U T) (v : ∀ q, (Q (g q)).Hom (R q)) (p) :
    (overPL g v p).comp (overPL f u (g p)) =
      overPL (f.comp g) (fun q => (v q).comp (u (g q))) p :=
  PLRing.Hom.ext
    (RingHom.ext (f.gOver_gOver (A := fun q => (P q).A) (X := fun q => (Q q).A) _ g _ p))
    (MonoidHom.ext (f.gOver_gOver (A := fun q => (P q).M) (X := fun q => (Q q).M) _ g _ p))

end Cross

/-! ## Tray source rings -/

variable (A : S.pt → Tray) {B : S.pt → Tray} (f : Geom T S) {D : T.pt → Tray}

lemma extractTray_src (p : S.pt) :
    (extractTray A p).src.comp (traySrcMap A p) = extractPL _ p :=
  PLRing.Hom.ext (RingHom.ext (extractTray_d0 A)) rfl

lemma dupTray_src (p : S.pt) :
    (dupTray A p).src.comp (traySrcMap A p) =
      (traySrcMap (tray A) p).comp
        ((mapPL (traySrcMap A) p).comp (dupPL _ p)) :=
  PLRing.Hom.ext (RingHom.ext (dupTray_d0 A))
    (MonoidHom.ext fun x => (map_id (dup x)).symm)

variable {A} in
lemma mapTray_src (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (mapTray u p).src.comp (traySrcMap A p) =
      (traySrcMap B p).comp (mapPL (fun q => (u q).src) p) :=
  PLRing.Hom.ext (RingHom.ext (mapTray_d0 u)) rfl

variable {A} in
lemma overTray_src (u : ∀ q, (A (f q)).Hom (D q)) (p : T.pt) :
    (overTray f u p).src.comp (traySrcMap A (f p)) =
      (traySrcMap D p).comp (overPL f (fun q => (u q).src) p) :=
  PLRing.Hom.ext (RingHom.ext (overTray_d0 f u)) rfl

/-! ## Residue -/

open PLRing.Hom (comp_assoc)

lemma extractTray_res (p : S.pt) :
    (extractTray A p).res =
      (extractPL (fun q => (A q).res) p).comp (trayResMap A p) := by
  apply (tray A p).res_ext
  apply (traySrcMap_isIso A p).cancel_right.mp
  rw [Tray.Hom.res_red, comp_assoc, comp_assoc, comp_assoc,
    trayResMap_square, extractTray_src, extractPL_mapPL]

lemma dupTray_res (p : S.pt) :
    (mapPL (trayResMap A) p).comp
        ((trayResMap (tray A) p).comp (dupTray A p).res) =
      (dupPL (fun q => (A q).res) p).comp (trayResMap A p) := by
  apply (tray A p).res_ext
  apply (traySrcMap_isIso A p).cancel_right.mp
  rw [comp_assoc _ _ (tray A p).red, comp_assoc _ _ (tray A p).red, Tray.Hom.res_red]
  simp only [comp_assoc, trayResMap_square, dupTray_src]
  rw [← comp_assoc (tray (tray A) p).red, ← comp_assoc (trayResMap (tray A) p),
    trayResMap_square, ← comp_assoc (mapPL (trayResMap A) p), mapPL_comp, dupPL_mapPL]
  rw [← comp_assoc, mapPL_comp]
  simp only [comp_assoc, trayResMap_square]

variable {A} in
lemma overTray_res (u : ∀ q, (A (f q)).Hom (D q)) (p : T.pt) :
    (trayResMap D p).comp (overTray f u p).res =
      (overPL f (fun q => (u q).res) p).comp (trayResMap A (f p)) := by
  apply (tray A (f p)).res_ext
  apply (traySrcMap_isIso A (f p)).cancel_right.mp
  rw [comp_assoc _ _ (tray A (f p)).red, Tray.Hom.res_red]
  simp only [comp_assoc, trayResMap_square, overTray_src]
  rw [← comp_assoc (tray D p).red, ← comp_assoc, trayResMap_square, mapPL_overPL,
    overPL_mapPL]
  simp only [Tray.Hom.res_red]

lemma mapPL_isIso {P Q : S.pt → PLRing} (u : ∀ q, (P q).Hom (Q q))
    (h : ∀ q, (u q).IsIso) (p : S.pt) : (mapPL u p).IsIso := by
  let v := fun q => (u q).symm (h q)
  exact PLRing.Hom.isIso (g := mapPL v p)
    (by simp [mapPL_comp, v, mapPL_id])
    (by simp [mapPL_comp, v, mapPL_id])

end Site.G

namespace PLRingSh.Map

open Site (G)
variable {A : PLRingSh S} {B : PLRingSh T} {f : Geom T S}

def ofCoact (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q))
    (h : ∀ p, (B.coact p).comp (u p) =
      (G.overPL f u p).comp (A.coact (f p))) :
    Map A B f :=
  .ofStalk u
    ((Geom.map_pull_iff_coact ..).mpr fun p => PLRing.Hom.congr_ring (h p))
    ((Geom.map_pull_iff_coact ..).mpr fun p => PLRing.Hom.congr_map (h p))

lemma coact (u : Map A B f) (p) :
    (B.coact p).comp (u.stalk p) =
      (G.overPL f u.stalk p).comp (A.coact (f p)) :=
  PLRing.Hom.ext
    (RingHom.ext ((Geom.map_pull_iff_coact ..).mp u.ring.good p))
    (MonoidHom.ext ((Geom.map_pull_iff_coact ..).mp u.log.good p))

end PLRingSh.Map

namespace Site.G

/-! ## Prescribing residue actions

In constructing a coaction on a tray family, one may simultaneously
require regularity of an anchor map on residue. Here the anchor
is just a map from a sheaf of log rings to the residue. The same
anchor can also help verify coaction axioms: ring/log maps are often
determined by their effects on residue (on the anchor suffices), plus
additional data. Here we package the residue calculations.
-/

open PLRing.Hom (comp_assoc)

variable (A : S.pt → Tray) (P : PLRingSh S) (a : ∀ q, (P.stalk q).Hom (A q).res)

/-- Induced map toward the germs of the tray. -/
def prescribeRes (p : S.pt) : (P.stalk p).Hom (tray A p).res :=
  ((trayResMap A p).symm (trayResMap_isIso ..)).comp ((mapPL a p).comp (P.coact p))

lemma prescribeRes_comp (p : S.pt) :
    (trayResMap A p).comp (prescribeRes A P a p) = (mapPL a p).comp (P.coact p) := by
  rw [prescribeRes, ← comp_assoc, PLRing.Hom.comp_symm, PLRing.Hom.id_comp]

/-- If `u` is a coaction, this condition gives regularity of the anchor. -/
def ResConstraint (u : ∀ q, (A q).Hom (tray A q)) : Prop :=
  ∀ p, (u p).res.comp (a p) = prescribeRes A P a p

namespace ResConstraint
variable {A P a} {u : ∀ q, (A q).Hom (tray A q)} (h : ResConstraint A P a u)
include h

lemma eqn (p) :
    (trayResMap A p).comp ((u p).res.comp (a p)) = (mapPL a p).comp (P.coact p) := by
  rw [h, prescribeRes_comp]

/-- Toward checking the extract law for a coaction. -/
lemma counit (p) :
    ((extractTray A p).comp (u p)).res.comp (a p) =
      (Tray.Hom.id (A p)).res.comp (a p) := by
  rw [Tray.Hom.comp_res, extractTray_res, comp_assoc, comp_assoc,
    h.eqn, ← comp_assoc, extractPL_mapPL, comp_assoc, P.isCoaction.counit,
    Tray.Hom.id_res]
  rfl

/-- Toward checking the duplicate law for a coaction. -/
lemma coassoc (p) :
    ((dupTray A p).comp (u p)).res.comp (a p) =
      ((mapTray u p).comp (u p)).res.comp (a p) := by
  apply (trayResMap_isIso (tray A) p).cancel_left.mp
  apply (mapPL_isIso _ (trayResMap_isIso A) p).cancel_left.mp
  rw [Tray.Hom.comp_res, Tray.Hom.comp_res, comp_assoc, comp_assoc _ (u p).res]
  rw [← comp_assoc (trayResMap (tray A) p), ← comp_assoc, dupTray_res,
    ← comp_assoc (trayResMap (tray A) p), trayResMap_natural]
  rw [comp_assoc, h.eqn, comp_assoc _ (trayResMap A p), h.eqn]
  rw [← comp_assoc, dupPL_mapPL, comp_assoc, P.isCoaction.coassoc]
  simp only [← comp_assoc, mapPL_comp]
  simp only [comp_assoc, h.eqn]

end ResConstraint
end Site.G

namespace TraySh

attribute [local implicit_reducible] Geom.id

open Site (G)
open PLRing.Hom (comp_assoc)

variable (P : PLRingSh S) (A : TraySh S)

/-- Make the anchor a map of sheaves, given compatibility with tray coaction. -/
def ofResConstraint (a : ∀ q, (P.stalk q).Hom (A.stalk q).res)
    (h : G.ResConstraint A.stalk P a A.coact) :
    P.Hom A.res :=
  .ofCoactVertical a fun p => by rw [← A.coact_res, comp_assoc, h.eqn]

variable {P A}

lemma resConstraint (a : P.Hom A.res) :
    G.ResConstraint A.stalk P a.stalk A.coact := by
  intro p
  apply (G.trayResMap_isIso A.stalk p).cancel_left.mp
  rw [← comp_assoc, A.coact_res, G.prescribeRes_comp]
  exact a.coact_vertical _

/-- Toward checking regularity of a map across sites (via `Map.ofCoact`). -/
lemma res_coact_over {f : Geom T S} {B : TraySh T}
    (a : P.Hom A.res) (b : P.Map B.res f)
    (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q))
    (h : ∀ q, (u q).res.comp (a.stalk (f q)) = b.stalk q)
    (p : T.pt) :
    ((B.coact p).comp (u p)).res.comp (a.stalk (f p)) =
      ((G.overTray f u p).comp (A.coact (f p))).res.comp (a.stalk (f p)) := by
  rw [Tray.Hom.comp_res, Tray.Hom.comp_res, comp_assoc, h]
  rw [comp_assoc]
  apply (G.trayResMap_isIso B.stalk p).cancel_left.mp
  rw [← comp_assoc, B.coact_res, b.coact, ← comp_assoc (G.trayResMap B.stalk p),
    G.overTray_res, comp_assoc, (resConstraint a).eqn]
  rw [← comp_assoc, G.overPL_mapPL]
  simp only [h]

end TraySh
end OAI.NumberTheory.Transcendence
