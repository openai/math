module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.UTrunc

/-!
# Truncation of tray sheaves and diagrams

`trunc`, `Map.IsTrunc`, descent across truncation; and
`U.shorter_isTrunc` et al. As usual, the construction
and maps are given pointwise by those of trays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp

namespace TraySh

variable {S T V : Site} {A A' : TraySh S} {B B' : TraySh T} {C : TraySh V}
    {f : Geom T S} {g : Geom V T} {K L L' L'' : ℕ∞}

namespace Map

/-- Truncation on stalks. -/
def IsTrunc (u : Map f A B) (L : ℕ∞) : Prop := ∀ z, (u.app z).IsTrunc L

namespace IsTrunc

section
variable {u : Map f A B} (h : u.IsTrunc L)
include h

lemma level : B.At L := fun z => (h z).level

lemma dry (ha : A.Dry) : B.Dry :=
  fun z => by
    apply bot_unique; intro y hy
    obtain ⟨x, hx, rfl⟩ := (h z).lifts_J hy
    rw [ha, Ideal.mem_bot] at hx
    rw [hx, map_zero]
    exact Ideal.zero_mem _

lemma res_isIso (hl : 1 ≤ L) : u.res.IsIso := fun z => (h z).res_isIso hl

lemma isIso (ha : A.At L) : u.IsIso := fun z => (h z).isIso (ha (f z))
end

lemma comp {u : Map f A B} {v : Map g B C} (hv : v.IsTrunc L') (hu : u.IsTrunc L)
    (le : L' ≤ L) : (v.comp u).IsTrunc L' :=
  fun z => (hv z).comp (hu (g z)) le

lemma of_comp {u : Map f A B} {v : Map g B C} (hu : u.IsTrunc L)
    (h : (v.comp u).IsTrunc L') : v.IsTrunc L' :=
  fun z => (hu (g z)).of_comp (h z)

lemma pre {u : A.Hom A'} {v : Map f A' B} (hv : v.IsTrunc L') (hu : u.IsTrunc L)
    (le : L' ≤ L) : (v.pre u).IsTrunc L' :=
  fun z => (hv z).comp (hu (f z)) le

lemma post {u : Map f A B} {v : B.Hom B'} (hu : u.IsTrunc L) (hv : v.IsTrunc L')
    (le : L' ≤ L) : (u.post v).IsTrunc L' :=
  fun z => (hv z).comp (hu z) le

/-! Vertical truncations. -/

variable {i : A.Hom A'} (h : i.IsTrunc L)
include h

lemma cancel {u v : Map f A' B} : u.pre i = v.pre i ↔ u = v :=
  ⟨fun e => Map.ext <| fun z => (h (f z)).cancel.mp (congr_app e z), fun e => e ▸ rfl⟩

lemma cancel_arrow {u v : A'.Arrow B} : u.comp i.arrow = v.comp i.arrow ↔ u = v := by
  refine ⟨?_, fun e => e ▸ rfl⟩
  suffices ∀ {f f' : Geom T S} {u : Map f A' B} {v : Map f' A' B},
      u.arrow.comp i.arrow = v.arrow.comp i.arrow → u.arrow = v.arrow from
    this (u := u.toMap) (v := v.toMap)
  intro f f' u v e
  rw [← pre_arrow, ← pre_arrow] at e
  have : f = f' := congrArg Arrow.base e
  subst f'
  exact arrow_inj.mpr (h.cancel.mp (arrow_inj.mp e))

variable (u : Map f A B) (hb : B.At L)

open Tray.Hom (comp_assoc)
open Site (G)

/-- Descend over a vertical truncation. -/
def lift : Map f A' B :=
  .ofCoact (fun z => (h (f z)).lift (u.app z) (hb z)) (fun z => by
    apply (h (f z)).cancel.mp
    rw [comp_assoc, comp_assoc, Tray.Hom.IsTrunc.lift_comp, u.coact, i.coact_vertical,
      ← comp_assoc _ _ (A.coact _), G.overTray_mapTray]
    simp only [Tray.Hom.IsTrunc.lift_comp])

lemma lift_app (z) : (h.lift u hb).app z = (h (f z)).lift (u.app z) (hb z) := rfl

@[simp] lemma lift_pre : (h.lift u hb).pre i = u :=
  Map.ext <| fun z => (h (f z)).lift_comp _ _

end IsTrunc

lemma IsIso.isTrunc {u : Map f A B} (h : u.IsIso) (ha : A.At L) : u.IsTrunc L :=
  fun z => (h z).isTrunc (ha (f z))

end Map

section
variable (A L)
namespace BuildTrunc
open Site (G)
open Tray.Hom (comp_assoc)

abbrev fam (z) := (A.stalk z).trunc L
abbrev i (z) := (A.stalk z).toTrunc L

@[no_expose]
def u (z) : (fam A L z).Hom (G.tray (fam A L) z) :=
  ((G.mapTray (i A L) z).comp (A.coact z)).truncLift
    (G.tray_at (fam A L) (fun _ => Tray.trunc_level _ _) z)

lemma u_i (z) :
    (u A L z).comp (i A L z) = (G.mapTray (i A L) z).comp (A.coact z) :=
  Tray.Hom.truncLift_comp ..

lemma coact : G.IsTrayCoaction (u A L) where
  counit z := Tray.trunc_cancel.mp (by
    rw [comp_assoc, u_i, ← comp_assoc, G.extractTray_mapTray, comp_assoc,
      A.isCoaction.counit, Tray.Hom.comp_id, Tray.Hom.id_comp])
  coassoc z := Tray.trunc_cancel.mp (by
    rw [comp_assoc, comp_assoc, u_i, ← comp_assoc, G.dupTray_mapTray,
      comp_assoc, A.isCoaction.coassoc]
    simp only [← comp_assoc, G.mapTray_comp, u_i])

end BuildTrunc

/-- Truncation by killing filtration level L. -/
def trunc : TraySh S :=
  ofCoalgebra _ (BuildTrunc.coact A L)

def toTrunc : A.Hom (A.trunc L) :=
  Map.ofCoactVertical (A' := A.trunc L) (BuildTrunc.i A L) (fun z => by
    unfold trunc; rw [ofCoalgebra_coact, BuildTrunc.u_i])

lemma toTrunc_app (z) :
    (A.toTrunc L).app z = (A.stalk z).toTrunc L := rfl

lemma toTrunc_isTrunc : (A.toTrunc L).IsTrunc L :=
  fun z => (A.stalk z).toTrunc_isTrunc L

lemma trunc_level : (A.trunc L).At L :=
  (A.toTrunc_isTrunc L).level

end

lemma trunc_cancel {u v : Map f (A.trunc L) B} :
    u.pre (A.toTrunc L) = v.pre (A.toTrunc L) ↔ u = v :=
  (A.toTrunc_isTrunc L).cancel

lemma toTrunc_res_isIso (A : TraySh S) (hl : 1 ≤ L) : (A.toTrunc L).res.IsIso :=
  (A.toTrunc_isTrunc L).res_isIso hl

lemma toTrunc_isIso (ha : A.At L) : (A.toTrunc L).IsIso :=
  (A.toTrunc_isTrunc L).isIso ha

lemma Dry.trunc (h : A.Dry) (L : ℕ∞) : (A.trunc L).Dry :=
  (A.toTrunc_isTrunc L).dry h

namespace Map

section
variable (u : Map f A B) (hb : B.At L)

def truncLift : Map f (A.trunc L) B :=
  (A.toTrunc_isTrunc L).lift u hb

lemma truncLift_app (z) : (u.truncLift hb).app z = (u.app z).truncLift (hb z) := rfl

@[simp] lemma truncLift_pre : (u.truncLift hb).pre (A.toTrunc L) = u :=
  (A.toTrunc_isTrunc L).lift_pre ..

lemma truncLift_iso_iff : (u.truncLift hb).IsIso ↔ u.IsTrunc L :=
  forall_congr' (fun z => (u.app z).truncLift_iso_iff (hb z))
end

def truncMap (u : Map f A B) (le : L' ≤ L) : Map f (A.trunc L) (B.trunc L') :=
  (u.post (B.toTrunc L')).truncLift ((B.trunc_level L').mono le)

lemma truncMap_app (u : Map f A B) (le : L' ≤ L) (z) :
    (u.truncMap le).app z = (u.app z).truncMap le := rfl

lemma truncMap_pre (u : Map f A B) (le : L' ≤ L) :
    (u.truncMap le).pre (A.toTrunc L) = u.post (B.toTrunc L') :=
  truncLift_pre ..

lemma id_truncMap (A : TraySh S) (L : ℕ∞) :
    (id A).truncMap (le_refl L) = id _ :=
  Map.ext <| fun z => Tray.Hom.id_truncMap (A.stalk z) L

lemma comp_truncMap (v : Map g B C) (u : Map f A B) (h : L'' ≤ L') (k : L' ≤ L) :
    (v.comp u).truncMap (h.trans k) = (v.truncMap h).comp (u.truncMap k) :=
  Map.ext <| fun z => (v.app z).comp_truncMap (u.app (g z)) h k

lemma IsTrunc.truncMap {u : Map f A B} (h : u.IsTrunc K) (le : L' ≤ L) (k : L' ≤ K) :
    (u.truncMap le).IsTrunc L' :=
  fun z => (h z).truncMap le k

lemma IsTrunc.truncMap_isIso {u : Map f A B} (h : u.IsTrunc K) (k : L ≤ K) :
    (u.truncMap (le_refl L)).IsIso :=
  fun z => (h z).truncMap_isIso k

lemma IsIso.truncMap {u : Map f A B} (h : u.IsIso) (L : ℕ∞) :
    (u.truncMap (le_refl L)).IsIso :=
  fun z => (h z).truncMap L

end Map

def Arrow.truncMap (u : A.Arrow B) (le : L' ≤ L) : (A.trunc L).Arrow (B.trunc L') :=
  (u.toMap.truncMap le).arrow

lemma Map.truncMap_arrow (u : Map f A B) (le : L' ≤ L) :
    (u.truncMap le).arrow = u.arrow.truncMap le := rfl

lemma Arrow.id_truncMap (A : TraySh S) (L : ℕ∞) :
    (id A).truncMap (le_refl L) = id _ :=
  congrArg Map.arrow (Map.id_truncMap ..)

lemma Arrow.comp_truncMap (v : B.Arrow C) (u : A.Arrow B) (h : L'' ≤ L') (k : L' ≤ L) :
    (v.comp u).truncMap (h.trans k) = (v.truncMap h).comp (u.truncMap k) :=
  congrArg Map.arrow (v.toMap.comp_truncMap u.toMap h k)

/-! ## U -/

namespace U

variable {P : PLRingSh S} {Q : PLRingSh T} {s : A.res.Hom P} {t : B.res.Hom Q}

lemma shorter_isTrunc (le : L' ≤ L) (s : A.res.Hom P) :
    (shorter le s).IsTrunc L' :=
  fun z => Tray.U.shorter_isTrunc le (s.stalk z)

variable (u : Map f A B) (p : P.Map Q f) (h : p.pre s = u.res.post t)

lemma map_isTrunc (le : L' ≤ L) (u : Map f A B) (p : P.Map Q f)
    (h : p.pre s = u.res.post t) (hu : u.IsTrunc K) (hp : p.IsIso) (k : L' ≤ K) :
    (map le u p h).IsTrunc L' :=
  fun z => Tray.U.map_isTrunc le (u.app z) (p.stalk z) (square_app h z) (hu z) (hp z) k

lemma map_isIso_trunc (hu : u.IsTrunc K) (hp : p.IsIso) (k : L ≤ K) :
    (map (le_refl L) u p h).IsIso :=
  (map_isTrunc le_rfl u p h hu hp k).isIso (level _ _)

end U

lemma Map.IsTrunc.plus {u : Map f A B} (h : u.IsTrunc K)
    (le : L' ≤ L) (k : L' ≤ K) : (u.plus le).IsTrunc L' :=
  fun z => (h z).plus le k

lemma Map.IsTrunc.plus_isIso {u : Map f A B} (h : u.IsTrunc K)
    (k : L ≤ K) : (u.plus (le_refl L)).IsIso :=
  (h.plus le_rfl k).isIso (plus_level _ _)
end TraySh

namespace TrayCoeffs

open CategoryTheory
variable {J : Type*} [Category* J]
variable {S T V : Sites J} {A A' : TrayCoeffs S} {B B' : TrayCoeffs T} {C : TrayCoeffs V}
    {f : T.Map S} {g : V.Map T} {K L L' L'' : ℕ∞}

namespace Map

/-- Truncation on stalks. -/
def IsTrunc (u : Map f A B) (L : ℕ∞) : Prop := ∀ z, (u.app z).IsTrunc L

namespace IsTrunc

section
variable {u : Map f A B} (h : u.IsTrunc L)
include h

lemma level : B.At L := fun z => (h z).level

lemma dry (ha : A.Dry) : B.Dry :=
  fun z => (h z).dry (ha z)

lemma res_isIso (hl : 1 ≤ L) : u.res.IsIso := fun z => (h z).res_isIso hl

lemma isIso (ha : A.At L) : u.IsIso := fun z => (h z).isIso (ha z)
end

lemma comp {u : Map f A B} {v : Map g B C} (hv : v.IsTrunc L') (hu : u.IsTrunc L)
    (le : L' ≤ L) : (v.comp u).IsTrunc L' :=
  fun z => (hv z).comp (hu z) le

lemma of_comp {u : Map f A B} {v : Map g B C} (hu : u.IsTrunc L)
    (h : (v.comp u).IsTrunc L') : v.IsTrunc L' :=
  fun z => (hu z).of_comp (h z)

lemma pre {u : A.Hom A'} {v : Map f A' B} (hv : v.IsTrunc L') (hu : u.IsTrunc L)
    (le : L' ≤ L) : (v.pre u).IsTrunc L' :=
  fun z => (hv z).pre (hu z) le

lemma post {u : Map f A B} {v : B.Hom B'} (hu : u.IsTrunc L) (hv : v.IsTrunc L')
    (le : L' ≤ L) : (u.post v).IsTrunc L' :=
  fun z => (hu z).post (hv z) le

/-! Vertical truncations. -/

variable {i : A.Hom A'} (h : i.IsTrunc L)
include h

lemma cancel {u v : Map f A' B} : u.pre i = v.pre i ↔ u = v :=
  ⟨fun e => Map.ext <| funext fun z => (h z).cancel.mp (congr_app e z), fun e => e ▸ rfl⟩

lemma cancel_arrow {u v : A'.Arrow B} : u.comp i.arrow = v.comp i.arrow ↔ u = v := by
  refine ⟨?_, fun e => e ▸ rfl⟩
  suffices ∀ {f f' : T.Map S} {u : Map f A' B} {v : Map f' A' B},
      u.arrow.comp i.arrow = v.arrow.comp i.arrow → u.arrow = v.arrow from
    this (u := u.toMap) (v := v.toMap)
  intro f f' u v e
  rw [← pre_arrow, ← pre_arrow] at e
  have : f = f' := congrArg Arrow.base e
  subst f'
  exact arrow_inj.mpr (h.cancel.mp (arrow_inj.mp e))

variable (u : Map f A B) (hb : B.At L)

/-- Descend over a vertical truncation. -/
@[implicit_reducible]
def lift : Map f A' B where
  app z := (h z).lift (u.app z) (hb z)
  naturality {z w} a := by
    apply (h w).cancel_arrow.mp
    rw [TraySh.Arrow.comp_assoc, TraySh.Arrow.comp_assoc,
      ← TraySh.Map.pre_arrow, TraySh.Map.IsTrunc.lift_pre, u.naturality,
      i.naturality, ← TraySh.Arrow.comp_assoc _ _ (A.move a).arrow,
      ← TraySh.Map.pre_arrow, TraySh.Map.IsTrunc.lift_pre]

lemma lift_app (z) : (h.lift u hb).app z = (h z).lift (u.app z) (hb z) := rfl

@[simp] lemma lift_pre : (h.lift u hb).pre i = u :=
  Map.ext <| funext fun z => (h z).lift_pre _ _

end IsTrunc

lemma IsIso.isTrunc {u : Map f A B} (h : u.IsIso) (ha : A.At L) : u.IsTrunc L :=
  fun z => (h z).isTrunc (ha z)

end Map

section
variable (A L)

/-- Truncation by killing filtration level L. -/
@[implicit_reducible]
def trunc : TrayCoeffs S where
  obj z := (A.obj z).trunc L
  move a := (A.move a).truncMap le_rfl
  move_id z := by rw [TraySh.Map.truncMap_arrow, A.move_id, TraySh.Arrow.id_truncMap]
  move_comp a b := by
    rw [TraySh.Map.truncMap_arrow, A.move_comp, TraySh.Arrow.comp_truncMap _ _ le_rfl le_rfl,
      TraySh.Map.truncMap_arrow, TraySh.Map.truncMap_arrow]

@[implicit_reducible]
def toTrunc : A.Hom (A.trunc L) where
  app z := (A.obj z).toTrunc L
  naturality a := by
    rw [← TraySh.Map.pre_arrow, ← TraySh.Map.post_arrow, TraySh.Map.arrow_inj]
    exact (A.move a).truncMap_pre le_rfl

lemma toTrunc_app (z) :
    (A.toTrunc L).app z = (A.obj z).toTrunc L := rfl

lemma toTrunc_isTrunc : (A.toTrunc L).IsTrunc L :=
  fun z => (A.obj z).toTrunc_isTrunc L

lemma trunc_level : (A.trunc L).At L :=
  (A.toTrunc_isTrunc L).level

end

lemma trunc_cancel {u v : Map f (A.trunc L) B} :
    u.pre (A.toTrunc L) = v.pre (A.toTrunc L) ↔ u = v :=
  (A.toTrunc_isTrunc L).cancel

lemma toTrunc_res_isIso (A : TrayCoeffs S) (hl : 1 ≤ L) : (A.toTrunc L).res.IsIso :=
  (A.toTrunc_isTrunc L).res_isIso hl

lemma toTrunc_isIso (ha : A.At L) : (A.toTrunc L).IsIso :=
  (A.toTrunc_isTrunc L).isIso ha

lemma Dry.trunc (h : A.Dry) (L : ℕ∞) : (A.trunc L).Dry :=
  (A.toTrunc_isTrunc L).dry h

namespace Map

section
variable (u : Map f A B) (hb : B.At L)

@[implicit_reducible]
def truncLift : Map f (A.trunc L) B :=
  (A.toTrunc_isTrunc L).lift u hb

lemma truncLift_app (z) : (u.truncLift hb).app z = (u.app z).truncLift (hb z) := rfl

@[simp] lemma truncLift_pre : (u.truncLift hb).pre (A.toTrunc L) = u :=
  (A.toTrunc_isTrunc L).lift_pre ..

lemma truncLift_iso_iff : (u.truncLift hb).IsIso ↔ u.IsTrunc L :=
  forall_congr' (fun z => (u.app z).truncLift_iso_iff (hb z))
end

@[implicit_reducible]
def truncMap (u : Map f A B) (le : L' ≤ L) : Map f (A.trunc L) (B.trunc L') where
  app z := (u.app z).truncMap le
  naturality a := ((u.post (B.toTrunc L')).truncLift ((B.trunc_level L').mono le)).naturality a

lemma truncMap_app (u : Map f A B) (le : L' ≤ L) (z) :
    (u.truncMap le).app z = (u.app z).truncMap le := rfl

lemma truncMap_pre (u : Map f A B) (le : L' ≤ L) :
    (u.truncMap le).pre (A.toTrunc L) = u.post (B.toTrunc L') :=
  Map.ext <| funext fun z => (u.app z).truncMap_pre le

lemma id_truncMap (A : TrayCoeffs S) (L : ℕ∞) :
    (id A).truncMap (le_refl L) = id _ :=
  Map.ext <| funext fun z => TraySh.Map.id_truncMap (A.obj z) L

lemma comp_truncMap (v : Map g B C) (u : Map f A B) (h : L'' ≤ L') (k : L' ≤ L) :
    (v.comp u).truncMap (h.trans k) = (v.truncMap h).comp (u.truncMap k) :=
  Map.ext <| funext fun z => (v.app z).comp_truncMap (u.app z) h k

lemma IsTrunc.truncMap {u : Map f A B} (h : u.IsTrunc K) (le : L' ≤ L) (k : L' ≤ K) :
    (u.truncMap le).IsTrunc L' :=
  fun z => (h z).truncMap le k

lemma IsTrunc.truncMap_isIso {u : Map f A B} (h : u.IsTrunc K) (k : L ≤ K) :
    (u.truncMap (le_refl L)).IsIso :=
  fun z => (h z).truncMap_isIso k

lemma IsIso.truncMap {u : Map f A B} (h : u.IsIso) (L : ℕ∞) :
    (u.truncMap (le_refl L)).IsIso :=
  fun z => (h z).truncMap L

end Map

@[implicit_reducible]
def Arrow.truncMap (u : A.Arrow B) (le : L' ≤ L) : (A.trunc L).Arrow (B.trunc L') :=
  (u.toMap.truncMap le).arrow

lemma Map.truncMap_arrow (u : Map f A B) (le : L' ≤ L) :
    (u.truncMap le).arrow = u.arrow.truncMap le := rfl

lemma Arrow.id_truncMap (A : TrayCoeffs S) (L : ℕ∞) :
    (id A).truncMap (le_refl L) = id _ :=
  congrArg Map.arrow (Map.id_truncMap ..)

lemma Arrow.comp_truncMap (v : B.Arrow C) (u : A.Arrow B) (h : L'' ≤ L') (k : L' ≤ L) :
    (v.comp u).truncMap (h.trans k) = (v.truncMap h).comp (u.truncMap k) :=
  congrArg Map.arrow (v.toMap.comp_truncMap u.toMap h k)

/-! ## U -/

namespace U

variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T} {s : A.res.Hom P} {t : B.res.Hom Q}

lemma shorter_isTrunc (le : L' ≤ L) (s : A.res.Hom P) :
    (shorter le s).IsTrunc L' :=
  fun z => TraySh.U.shorter_isTrunc le (s.app z)

variable (u : Map f A B) (p : PLRingCoeffs.Map f P Q) (h : p.pre s = u.res.post t)

lemma map_isTrunc (le : L' ≤ L) (u : Map f A B) (p : PLRingCoeffs.Map f P Q)
    (h : p.pre s = u.res.post t) (hu : u.IsTrunc K) (hp : p.IsIso) (k : L' ≤ K) :
    (map le u p h).IsTrunc L' :=
  fun z => TraySh.U.map_isTrunc le (u.app z) (p.app z) (square_app h z) (hu z) (hp z) k

lemma map_isIso_trunc (hu : u.IsTrunc K) (hp : p.IsIso) (k : L ≤ K) :
    (map (le_refl L) u p h).IsIso :=
  (map_isTrunc le_rfl u p h hu hp k).isIso (level _ _)

end U

lemma Map.IsTrunc.plus {u : Map f A B} (h : u.IsTrunc K)
    (le : L' ≤ L) (k : L' ≤ K) : (u.plus le).IsTrunc L' :=
  fun z => (h z).plus le k

lemma Map.IsTrunc.plus_isIso {u : Map f A B} (h : u.IsTrunc K)
    (k : L ≤ K) : (u.plus (le_refl L)).IsIso :=
  (h.plus le_rfl k).isIso (plus_level _ _)

/-! ## Reindexing -/

open CategoryTheory

variable {I : Type*} [Category* I] (F : I ⥤ J)

lemma Map.IsTrunc.reindex {u : Map f A B} (h : u.IsTrunc L) :
    (u.reindex F).IsTrunc L :=
  fun z => h (F.obj z)

lemma reindex_trunc : (A.trunc L).reindex F = (A.reindex F).trunc L := rfl

attribute [local irreducible] TraySh.trunc TraySh.Map.truncMap
lemma preMap_trunc {F G : I ⥤ J} (η : F ⟶ G) :
    (A.trunc L).preMap η = (A.preMap η).truncMap (le_refl L) := rfl

lemma reindex_toTrunc :
    (A.toTrunc L).reindex F = (A.reindex F).toTrunc L := rfl

lemma Map.reindex_truncMap (u : Map f A B) (le : L' ≤ L) :
    (u.truncMap le).reindex F = (u.reindex F).truncMap le := rfl

end TrayCoeffs
end OAI.NumberTheory.Transcendence
