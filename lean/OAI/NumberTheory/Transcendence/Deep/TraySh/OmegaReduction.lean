module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaApply

/-!
# Transport from residue of forms to special fiber

In coarse evaluation we use the universal tray on the residue of the
forms tray. Map this into U(special fiber); this is an isomorphism on
all stalks.

The special fiber is axiomatized by `PLRingCoeffs.Chart.IsReduction`.
See `PLRingSh.Chart.fam_isReduction` to apply with actual reductions
of log schemes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

universe u v w z
variable {J I : Type*} [Category* J] [Category* I] {L L' : ℕ∞}

namespace PLRingCoeffs.Chart

variable {X Y X' Y' : Sites J} {f : Y.Map X}
variable {B : PLRing.{u, u}} {C : PLRing.{w, w}}
variable {d : PDBase B} {e : PDBase C}

lemma Valid.map_iso {P : PLRingCoeffs X} {R : PLRingCoeffs Y}
    {c : Chart B P} {t : Chart B R} (v : c.Valid d) (v' : t.Valid d) (L)
    {p : Map f P R} (hp : p.IsIso) (s : c.post p = t) :
    (v.map v' (le_refl L) d.map_id p s).IsIso :=
  TrayCoeffs.U.map_isIso L _ _ _ (fun _ _ => Tray.Hom.id_isIso) hp

/-- Special fiber. -/
structure IsReduction {P : PLRingCoeffs X} {R : PLRingCoeffs Y}
    (c : Chart B P) (d : PDBase B) (q : Map f P R) (t : Chart B R) : Prop where
  comm : c.post q = t
  quot (i x) : ((q.app i).stalk x).IsQuot
    (Ideal.span {((c.app i).stalk (f.app i x)).ring d.π})

namespace IsReduction

variable {R : PLRingCoeffs Y} {t : Chart B R}

section
variable {P : PLRingCoeffs X} {c : Chart B P} {q : Map f P R} (r : c.IsReduction d q t)
include r

lemma isLog (i) : (R.obj i).log.IsLog :=
  fun x => (r.quot i x).isLog

lemma valid : t.Valid d :=
  t.valid d r.isLog (fun i x => by
    rw [← r.comm]
    exact ((r.quot i x).eq_zero _).mpr (Ideal.subset_span rfl))

lemma reindex (G : I ⥤ J) :
    (c.reindex G).IsReduction d (q.reindex G) (t.reindex G) :=
  ⟨congrArg (fun a => a.reindex G) r.comm, fun _ => r.quot _⟩

end

variable {P : PLRingCoeffs.{_, v, v} X} {c : Chart B P} {D : DiffCoeffs P}
    {q : Map f P R} (r : c.IsReduction d q t) (h : D.AllowsBase c)

def lift : Map f (h.tray d).res R :=
  (h.drop_quot d).lift r.isLog q (fun i x => (r.quot i x).ker.ge)

lemma lift_drop : (r.lift h).pre (h.drop d) = q :=
  Map.IsQuot.lift_pre ..

lemma lift_drop_arrow :
    (r.lift h).arrow.comp (h.drop d).arrow = q.arrow :=
  Map.IsQuot.lift_comp ..

lemma lift_comm :
    (c.post (h.drop d)).post (r.lift h) = t :=
  (congrArg c.post (r.lift_drop h)).trans r.comm

lemma lift_iso : (r.lift h).IsIso :=
  fun i x => (h.drop_quot d i _).iso_of_comp (by
    have eq := PLRingSh.Map.congr_stalk (Map.congr_app (r.lift_drop h) i) x
    exact (show PLRing.Hom.IsQuot ((((r.lift h).pre (h.drop d)).app i).stalk x) _ from
      eq.symm ▸ r.quot i x))

/-- Map U of the drop to U of the reduction. -/
abbrev specialize (L) : TrayCoeffs.Map f ((h.drop_valid d).univ L) (r.valid.univ L) :=
  (h.drop_valid d).map r.valid (le_refl L) d.map_id (r.lift h) (r.lift_comm h)

lemma specialize_scal (L) :
    ((h.drop_valid d).base L).scal.Maps (r.valid.base L).scal (.id _)
      (r.specialize h L).cdga.arrow :=
  (h.drop_valid d).map_scal ..

lemma specialize_iso (L) : (r.specialize h L).IsIso :=
  Valid.map_iso _ _ _ (r.lift_iso h) _

set_option maxHeartbeats 700000 in
lemma specialize_drop (v : c.Valid d) (L) :
    (r.specialize h L).pre (h.dropU d v L) =
      v.map r.valid (le_refl L) d.map_id q r.comm := by
  apply TrayCoeffs.Map.arrow_injective
  unfold specialize DiffCoeffs.AllowsBase.dropU
  have h₁ : c.post (h.drop d) = (c.post (h.drop d)).pre (PLRing.Hom.id B) :=
    (Chart.pre_id _).symm
  have h₂ : (c.post (h.drop d)).post (r.lift h) = t.pre (PLRing.Hom.id B) :=
    (r.lift_comm h).trans (Chart.pre_id _).symm
  have comp := Valid.comp_map v (h.drop_valid d) r.valid (le_refl L) d.map_id (r.lift h) h₂
    (le_refl L) d.map_id (h.drop d) h₁
  rw [TrayCoeffs.Map.pre_arrow, ← TrayCoeffs.Map.comp_arrow, comp]
  exact Valid.map_arrow_congr (p := (r.lift h).comp (h.drop d)) (q := q)
    (h' := r.comm.trans (Chart.pre_id _).symm) rfl
    ((Map.comp_arrow (r.lift h) (h.drop d)).trans (r.lift_drop_arrow h))

attribute [local irreducible] Diff.AllowsBase.tray Diff.AllowsBase.incl
lemma reindex_lift (G : I ⥤ J) :
    (r.lift h).reindex G = (r.reindex G).lift (h.reindex G) := rfl

lemma reindex_specialize (G : I ⥤ J) :
    (r.specialize h L).reindex G = (r.reindex G).specialize (h.reindex G) L := rfl

variable {f' : Y'.Map X'} {g : X'.Map X} {g' : Y'.Map Y}
variable {Q : PLRingCoeffs.{_, z, z} X'} {E : DiffCoeffs Q} {c' : Chart C Q}
variable {R' : PLRingCoeffs Y'} {t' : Chart C R'} {q' : Map f' Q R'}
variable (r' : c'.IsReduction e q' t') (k : E.AllowsBase c')
variable (le : L' ≤ L) {φ : B.Hom C} (m : d.Map e φ)
variable {p : Map g P Q} (hp : D.Allows E p) (s : c.post p = c'.pre φ)
variable (p' : Map g' R R') (sq : p'.arrow.comp q.arrow = q'.arrow.comp p.arrow)

include r r' s sq in
lemma square : t.post p' = t'.pre φ := by
  rw [← r.comm, ← r'.comm, post_pre, ← s, post_post, post_post]
  apply post_congr
  rwa [Map.comp_arrow, Map.comp_arrow]

include sq

lemma lift_nat :
    p'.arrow.comp (r.lift h).arrow =
      (r'.lift k).arrow.comp (h.map d k e m hp s).res.arrow := by
  apply (h.drop_quot d).ext_arrow r'.isLog
  rw [Arrow.comp_assoc, lift_drop_arrow, sq,
    Arrow.comp_assoc, ← Map.pre_arrow, DiffCoeffs.AllowsBase.map_drop, Map.post_arrow,
    ← Arrow.comp_assoc, lift_drop_arrow]

set_option maxHeartbeats 700000 in
lemma specialize_nat :
    (r.valid.map r'.valid le m p' (r.square r' s p' sq)).arrow.comp (r.specialize h L).arrow =
      (r'.specialize k L').arrow.comp (h.coarseU d k e le m hp s).arrow := by
  unfold specialize DiffCoeffs.AllowsBase.coarseU
  have h₁ : (c.post (h.drop d)).post (r.lift h) = t.pre (PLRing.Hom.id B) :=
    (r.lift_comm h).trans (Chart.pre_id _).symm
  have h₂ : (c'.post (k.drop e)).post (r'.lift k) = t'.pre (PLRing.Hom.id C) :=
    (r'.lift_comm k).trans (Chart.pre_id _).symm
  have c₁ := Valid.comp_map (h.drop_valid d) r.valid r'.valid le m p' (r.square r' s p' sq)
    (le_refl L) d.map_id (r.lift h) h₁
  have c₂ := Valid.comp_map (h.drop_valid d) (k.drop_valid e) r'.valid (le_refl L') e.map_id
    (r'.lift k) h₂ le m (h.map d k e m hp s).res (h.drop_nat d k e m hp s)
  rw [← TrayCoeffs.Map.comp_arrow, ← TrayCoeffs.Map.comp_arrow, c₁, c₂]
  exact Valid.map_arrow_congr (p := p'.comp (r.lift h))
    (q := (r'.lift k).comp (h.map d k e m hp s).res)
    (h' := Valid.map_comp_chart
      ((r'.lift_comm k).trans (Chart.pre_id _).symm) (h.drop_nat d k e m hp s)) rfl
    ((Map.comp_arrow p' (r.lift h)).trans
      ((r.lift_nat h r' k m hp s p' sq).trans
        (Map.comp_arrow (r'.lift k) (h.map d k e m hp s).res).symm))

end IsReduction
end PLRingCoeffs.Chart

namespace PLRingSh.Chart

variable {S T : LogSch} {B : PLRing.{0, 0}}

lemma IsReduction.isQuot {c : LogSch.Chart B S} {d : PDBase B} {i : T ⟶ S}
    (hi : c.IsReduction d.pd.ideal i) (x) :
    (i.stalkMap x).IsQuot (Ideal.span {((c.stalk (i.hom x)).ring d.π)}) where
  surj := hi.stalk_surjective x
  ker := (hi.ker_stalk x).trans ((Ideal.map_span _ {d.π}).trans (by rw [Set.image_singleton]; rfl))
  strict := hi.strict x
  isLog := T.isLog x

lemma fam_isReduction {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {i : T ⟶ S}
    (c : LogSch.Chart B S) (d : PDBase B) (η : LogFam.DMap Y X i)
    (red : ∀ j, (c.pull (X.obj j).π).IsReduction d.pd.ideal (η.app j).hom) :
    (c.fam X).IsReduction d η.plsMap ((c.pull i).fam Y) where
  comm := c.fam_post η
  quot j x := (red j).isQuot x

end PLRingSh.Chart
end OAI.NumberTheory.Transcendence
