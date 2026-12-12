module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.OmegaSh
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Compare
public import OAI.NumberTheory.Transcendence.Deep.TraySh.UChart

/-!
# Tray evaluation in differential forms

Everything here works across diagrams. See namespaces
`Diff.AllowsBase`, `DiffSh.AllowsBase`, `DiffCoeffs.AllowsBase`.

For h : D.AllowsBase c and d : PDBase B,

* `h.coarse d L` compares U of residue forms to Ω/Fil L via Ω.plus.
* `h.fine d hf L` compares U to Ω/Fil L directly, when hf : d.π = 0.
* `h.fineFull d hf ha` to Ω itself if Ω.At L.

All are strictly natural (also allowing L to vary) and compatible as
zigzags (to compare fine to coarse via a PD map, factor via coarse
at source). Base-compatible so linear on cohomology.

Comparison is by filtered quasi-isomorphisms when

* D.GoodBase c: forms agree with relative log forms, good coordinates
* d.tray.Safe L: L finite, or some positive integer kills base
* base and coefficient universes same; using `Tray.Poincare`.

Everything pointwise (on stalks); commutes definitionally with reindexing.

Unification hint if using coarse U(drop) across levels of this API:
`attribute [local irreducible] Diff.AllowsBase.tray Diff.AllowsBase.incl`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function
universe u v w z
variable {L L' : ℕ∞}

namespace Tray

/-- In eval comparison, the target need not itself be truncated. -/
lemma U.eval_fq' {B : Tray.{u}} {P : PLRing.{v, w}} {f : B.res.Hom P}
    {T : Tray.{max u v w}} {d : UBase f T} [Poincare.{max u v w}]
    (h : UBase.Chart.{max u v w} d L) (hs : B.Safe L) :
    (eval L d).FQ := by
  apply ((T.toTrunc_isTrunc L).plus_isIso le_rfl).fq.cancel_left.mp
  change (Hom.comp ((T.toTrunc L).plus (le_refl L)) (eval L d)).FQ
  rw [plus_eval]
  exact eval_fq (h.map_trunc (T.toTrunc_isTrunc L) le_rfl) (T.trunc_level L) hs

lemma trunc_J_bot {T : Tray} (h : T.J = ⊥) (L : ℕ∞) :
    (T.trunc L).J = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (T.toTrunc_isTrunc L).lifts_J hy
  rw [h, Ideal.mem_bot] at hx
  rw [hx, map_zero]
  exact Ideal.zero_mem _

namespace U

variable {B T : Tray} {P : PLRing} {f : B.res.Hom P}
    (d : UBase f T) (ha : T.At L) (h : T.J = ⊥)

lemma directEval_x (a : P.A) (b : T.deg0) (hb : T.red0 b = d.residue.ring a) :
    (directEval d ha h).f0 (x L f a) = b := by
  apply (T.red_isIso h).ring_bijective.injective
  rw [← Hom.res_red_ring, red_x, hb]
  exact PLRing.Hom.congr_ring (directEval_residue d ha h) a

lemma directEval_m (n : P.M) (b : T.log.M) (hb : T.redM b = d.residue.map n) :
    (directEval d ha h).map (m L f n) = b := by
  apply (T.red_isIso h).map_bijective.injective
  rw [← Hom.res_red_map, red_m, hb]
  exact PLRing.Hom.congr_map (directEval_residue d ha h) n

end U
end Tray

namespace Diff.AllowsBase

open Tray

variable {B : PLRing.{u, u}} {P : PLRing.{v, v}}
    {D : Diff P.log} {c : B.Hom P} (h : D.AllowsBase c) (d : PDBase B)

/-! ## Chart criterion -/

lemma eval_chart {Q : PLRing} (g : P.Hom Q) (v : d.Valid (g.comp c))
    (r : Q.Hom (h.tray d).res) (hr : r.comp g = h.drop d)
    (epi : ∀ {T : Tray.{v}} (a b : Q.Hom T.res), a.comp g = b.comp g → a = b)
    (good : D.GoodBase c) (safe : d.tray.Safe L) :
    UBase.Chart.{v} (v.evalData (h.base d) r
      (by rw [← PLRing.Hom.comp_assoc, hr]; rfl)) L :=
  UBase.chart_of_coord_epi d.src c g (h.incl d)
    v.boundary_drop.symm rfl hr.symm safe good.coord epi
    (fun b a ha => ⟨_, h.lift_base d b a good.full ha, h.lift_incl d b a good.full ha⟩)
    (fun _ _ _ => h.hom_ext d)

/-! ## Coarse -/

lemma drop_valid : d.Valid ((h.drop d).comp c) :=
  ⟨_, h.base_res d⟩

abbrev coarseData : UBase (h.drop_valid d).boundary (h.tray d) :=
  (h.drop_valid d).evalData (h.base d) (.id _) rfl

lemma coarse_chart (good : D.GoodBase c) (safe : d.tray.Safe L) :
    UBase.Chart.{v} (h.coarseData d) L :=
  h.eval_chart d (h.drop d) (h.drop_valid d) (.id _) rfl
    (fun {T} _ _ => (h.drop_quot d).ext T.res_isLog) good safe

/-- Coarse evaluation into the plus construction. -/
abbrev coarse (L : ℕ∞) : ((h.drop_valid d).univ L).Hom ((h.tray d).plus L) :=
  U.eval L (h.coarseData d)

lemma coarse_base :
    (h.coarse d L).comp ((h.drop_valid d).base L) =
      ((h.tray d).plusBase L).comp (h.base d) :=
  U.eval_base L (h.coarseData d)

lemma coarse_residue :
    (h.coarse d L).res.comp ((h.drop_valid d).residue L) =
      ((h.tray d).plusBase L).res :=
  U.eval_residue L (h.coarseData d)

/-! ## Fine -/

variable (hf : d.π = 0) (ha : (h.tray d).At L)

abbrev fineData (hf : d.π = 0) : UBase (d.valid_zero hf c).boundary (h.tray d) :=
  (d.valid_zero hf c).evalData (h.base d) (h.drop d) rfl

lemma fine_chart (good : D.GoodBase c) (safe : d.tray.Safe L) :
    UBase.Chart.{v} (h.fineData d hf) L :=
  h.eval_chart d (.id _) (d.valid_zero hf c) (h.drop d) rfl
    (fun _ _ t => t) good safe

/-- Fine evaluation into Ω (if bounded). -/
abbrev fineFull (hf : d.π = 0) (ha : (h.tray d).At L) :
    ((d.valid_zero hf c).univ L).Hom (h.tray d) :=
  U.directEval (h.fineData d hf) ha (h.fine_J d hf)

/-- Fine evaluation into truncated Ω. -/
abbrev fine (hf : d.π = 0) (L : ℕ∞) :
    ((d.valid_zero hf c).univ L).Hom ((h.tray d).trunc L) :=
  U.directEval ((h.fineData d hf).map ((h.tray d).toTrunc L))
    ((h.tray d).trunc_level L) (trunc_J_bot (h.fine_J d hf) L)

lemma fineFull_base :
    (h.fineFull d hf ha).comp ((d.valid_zero hf c).base L) = h.base d :=
  U.directEval_base ..

lemma fineFull_residue :
    (h.fineFull d hf ha).res.comp ((d.valid_zero hf c).residue L) = h.drop d :=
  U.directEval_residue ..

lemma fineFull_x (a) :
    (h.fineFull d hf ha).f0 (U.x L _ a) = D.base a :=
  U.directEval_x _ _ _ _ _ rfl

lemma fineFull_m (m) :
    (h.fineFull d hf ha).map (U.m L _ m) = m :=
  U.directEval_m _ _ _ _ _ rfl

lemma fine_base :
    (h.fine d hf L).comp ((d.valid_zero hf c).base L) =
      ((h.tray d).toTrunc L).comp (h.base d) :=
  U.directEval_base ..

lemma fine_residue :
    (h.fine d hf L).res.comp ((d.valid_zero hf c).residue L) =
      ((h.tray d).toTrunc L).res.comp (h.drop d) :=
  U.directEval_residue ..

lemma fine_x (a) :
    (h.fine d hf L).f0 (U.x L _ a) = ((h.tray d).toTrunc L).f0 (D.base a) :=
  U.directEval_x _ _ _ _ _ (((h.tray d).toTrunc L).res_red_ring _).symm

lemma fine_m (m) :
    (h.fine d hf L).map (U.m L _ m) = ((h.tray d).toTrunc L).map m :=
  U.directEval_m _ _ _ _ _ (((h.tray d).toTrunc L).res_red_map _).symm

lemma fineFull_trunc :
    ((h.tray d).toTrunc L).comp (h.fineFull d hf ha) = h.fine d hf L :=
  U.eq_directEval _ _ _ (by rw [UBase.map_comp, fineFull, U.directEval_under])

/-! ## Fine to coarse -/

/-- U of the drop map, defined whenever the chart is valid. -/
abbrev dropU (v : d.Valid c) (L : ℕ∞) :
    (v.univ L).Hom ((h.drop_valid d).univ L) :=
  v.map (h.drop_valid d) le_rfl d.map_id (h.drop d) rfl

lemma coarse_dropU :
    (h.coarse d L).comp (h.dropU d (d.valid_zero hf c) L) = U.eval L (h.fineData d hf) :=
  U.eval_map ..

lemma coarse_fineFull :
    ((h.tray d).plusRetract ha (h.fine_J d hf)).comp
      ((h.coarse d L).comp (h.dropU d (d.valid_zero hf c) L)) =
        h.fineFull d hf ha := by
  rw [coarse_dropU, plusRetract_eval]

lemma coarse_fine :
    (((h.tray d).trunc L).plusRetract ((h.tray d).trunc_level L)
      (trunc_J_bot (h.fine_J d hf) L)).comp
      ((((h.tray d).toTrunc L).plus (le_refl L)).comp ((h.coarse d L).comp
        (h.dropU d (d.valid_zero hf c) L))) = h.fine d hf L := by
  rw [coarse_dropU, U.plus_eval, plusRetract_eval]

lemma dropU_iso (hf : d.π = 0) :
    (h.dropU d (d.valid_zero hf c) L).IsIso :=
  U.map_isIso _ _ _ _ Hom.id_isIso (h.drop_iso d hf)

/-! ## Naturality -/

section
variable {C : PLRing.{w, w}} {Q : PLRing.{z, z}} {E : Diff Q.log} {c' : C.Hom Q}
variable (k : E.AllowsBase c') (e : PDBase C) (le : L' ≤ L)
variable {φ : B.Hom C} (m : d.Map e φ) {p : P.Hom Q} (hp : D.Allows E p.log)
variable (s : p.comp c = c'.comp φ)

lemma drop_nat :
    (h.map d k e m hp s).res.comp ((h.drop d).comp c) =
      ((k.drop e).comp c').comp φ := by
  rw [← PLRing.Hom.comp_assoc, map_drop, PLRing.Hom.comp_assoc, s]
  rfl

/-- Map on U of the drops. -/
abbrev coarseU (le : L' ≤ L) (m : d.Map e φ) (hp : D.Allows E p.log)
    (s : p.comp c = c'.comp φ) :
    ((h.drop_valid d).univ L).Hom ((k.drop_valid e).univ L') :=
  (h.drop_valid d).map (k.drop_valid e) le m (h.map d k e m hp s).res
    (h.drop_nat d k e m hp s)

lemma coarse_nat :
    ((h.map d k e m hp s).plus le).comp (h.coarse d L) =
      (k.coarse e L').comp (h.coarseU d k e le m hp s) :=
  U.eval_naturality _ _ _ _ _ _ _
    (UBase.ext (h.map_base d k e m hp s) rfl)

lemma dropU_nat (v : d.Valid c) (v' : e.Valid c') :
    (h.coarseU d k e le m hp s).comp (h.dropU d v L) =
      (k.dropU e v' L').comp (v.map v' le m p s) := by
  unfold coarseU dropU PDBase.Valid.map
  rw [U.comp_map, U.comp_map]
  exact U.map_congr rfl (h.map_drop d k e m hp s)

lemma fineData_nat (kf : e.π = 0) :
    (h.fineData d hf).map (h.map d k e m hp s) =
      (k.fineData e kf).pull _ p ((d.valid_zero hf c).square (e.valid_zero kf c') m s) :=
  UBase.ext (h.map_base d k e m hp s) (h.map_drop d k e m hp s)

lemma fineFull_nat (kf : e.π = 0) (ka : (k.tray e).At L') :
    (h.map d k e m hp s).comp (h.fineFull d hf ha) =
      (k.fineFull e kf ka).comp ((d.valid_zero hf c).map (e.valid_zero kf c') le m p s) :=
  U.directEval_naturality _ _ _ _ _ _ _ _ _ _ _
    (h.fineData_nat d hf k e m hp s kf)

lemma fine_nat (kf : e.π = 0) :
    ((h.map d k e m hp s).truncMap le).comp (h.fine d hf L) =
      (k.fine e kf L').comp ((d.valid_zero hf c).map (e.valid_zero kf c') le m p s) :=
  U.directEval_naturality _ _ _ _ _ _ _ _ _ _ _ (by
    rw [← UBase.map_comp, Hom.truncMap_comp, UBase.map_comp,
      h.fineData_nat d hf k e m hp s kf, UBase.pull_map])

end

/-! ## Comparison -/

variable {B : PLRing.{u, u}} {P : PLRing.{u, u}}
    {D : Diff P.log} {c : B.Hom P} (h : D.AllowsBase c) (d : PDBase B)
    (hf : d.π = 0) (ha : (h.tray d).At L)
    [Poincare.{u}] (good : D.GoodBase c) (safe : d.tray.Safe L)
include good safe

lemma coarse_fq : (h.coarse d L).FQ :=
  U.eval_fq' (h.coarse_chart d good safe) safe

lemma fineFull_fq : (h.fineFull d hf ha).FQ :=
  U.directEval_fq (h.fine_chart d hf good safe) _ safe _

lemma fine_fq : (h.fine d hf L).FQ :=
  U.directEval_fq
    ((h.fine_chart d hf good safe).map_trunc ((h.tray d).toTrunc_isTrunc L) le_rfl)
    _ safe _

end Diff.AllowsBase

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp
attribute [local irreducible] Diff.AllowsBase.tray Diff.AllowsBase.incl

variable {J I : Type*} [Category* J] [Category* I]

namespace DiffSh.AllowsBase

variable {X Y : Site}

section

variable {B : PLRing.{u, u}} {P : PLRingSh.{_, v, v} X}
    {D : DiffSh P.log} {c : PLRingSh.Chart B P}
    (h : D.AllowsBase c) (d : PDBase B)

lemma tray_safe (safe : d.tray.Safe L) : (h.tray d).Safe L :=
  (h.base d).safe safe

/-! ### Coarse -/

/-- Evaluation from U of the residue of Ω, into Ω.plus. -/
def coarse (L : ℕ∞) : ((h.drop_valid d).univ L).Hom ((h.tray d).plus L) :=
  (h.drop_valid d).eval L (h.base d) (.id _) rfl

lemma coarse_app (x) : (h.coarse d L).app x = (h x).coarse d L := rfl

lemma coarse_base :
    ((h.drop_valid d).base L).post (h.coarse d L) =
      (h.base d).post ((h.tray d).plusBase L) :=
  (h.drop_valid d).eval_base ..

lemma coarse_scal :
    ((h.drop_valid d).base L).scal.Maps
      ((h.base d).post ((h.tray d).plusBase L)).scal (.id _)
      (h.coarse d L).cdga.arrow :=
  TraySh.Chart.scal_post _ (h.coarse_base d)

lemma coarse_residue :
    (h.coarse d L).res.pre ((h.drop_valid d).residue L) =
      ((h.tray d).plusBase L).res :=
  (h.drop_valid d).eval_residue ..

/-! ### Fine -/

variable (hf : d.π = 0) (ha : (h.tray d).At L)

lemma tray_dry (hf : d.π = 0) : (h.tray d).Dry :=
  fun x => (h x).fine_J d hf

/-- Fine evaluation into Ω itself, when bounded. -/
def fineFull (hf : d.π = 0) (ha : (h.tray d).At L) :
    ((c.valid_zero d hf).univ L).Hom (h.tray d) :=
  (c.valid_zero d hf).direct (h.base d) (h.drop d) rfl ha (h.tray_dry d hf)

lemma fineFull_app (x) :
    (h.fineFull d hf ha).app x = (h x).fineFull d hf (ha x) := rfl

lemma fineFull_base :
    ((c.valid_zero d hf).base L).post (h.fineFull d hf ha) = h.base d :=
  (c.valid_zero d hf).direct_base ..

lemma fineFull_scal :
    ((c.valid_zero d hf).base L).scal.Maps (h.base d).scal (.id _)
      (h.fineFull d hf ha).cdga.arrow :=
  TraySh.Chart.scal_post _ (h.fineFull_base d hf ha)

lemma fineFull_residue :
    (h.fineFull d hf ha).res.pre ((c.valid_zero d hf).residue L) = h.drop d :=
  (c.valid_zero d hf).direct_residue ..

/-- Fine evaluation from U into truncated Ω. -/
def fine (hf : d.π = 0) (L : ℕ∞) :
    ((c.valid_zero d hf).univ L).Hom ((h.tray d).trunc L) :=
  (c.valid_zero d hf).direct
    ((h.base d).post ((h.tray d).toTrunc L))
    ((h.drop d).post ((h.tray d).toTrunc L).res)
    (congrArg (h.base d).source.post (((h.tray d).toTrunc L).res_red))
    ((h.tray d).trunc_level L) ((h.tray_dry d hf).trunc L)

lemma fine_app (x) : (h.fine d hf L).app x = (h x).fine d hf L := rfl

lemma fine_base :
    ((c.valid_zero d hf).base L).post (h.fine d hf L) =
      (h.base d).post ((h.tray d).toTrunc L) :=
  (c.valid_zero d hf).direct_base ..

lemma fine_scal :
    ((c.valid_zero d hf).base L).scal.Maps
      ((h.base d).post ((h.tray d).toTrunc L)).scal (.id _)
      (h.fine d hf L).cdga.arrow :=
  TraySh.Chart.scal_post _ (h.fine_base d hf)

lemma fine_residue :
    (h.fine d hf L).res.pre ((c.valid_zero d hf).residue L) =
      (h.drop d).post ((h.tray d).toTrunc L).res :=
  (c.valid_zero d hf).direct_residue ..

lemma fineFull_trunc :
    (h.fineFull d hf ha).post ((h.tray d).toTrunc L) = h.fine d hf L :=
  TraySh.Map.ext <| fun x => (h x).fineFull_trunc d hf (ha x)

/-! ### Fine to coarse -/

/-- U of drop, if chart valid. -/
abbrev dropU (v : c.Valid d) (L : ℕ∞) :
    (v.univ L).Hom ((h.drop_valid d).univ L) :=
  v.map (h.drop_valid d) le_rfl d.map_id (h.drop d) rfl

lemma dropU_app (v : c.Valid d) (x) :
    (h.dropU d v L).app x = (h x).dropU d (v x) L := rfl

lemma dropU_iso (hf : d.π = 0) : (h.dropU d (c.valid_zero d hf) L).IsIso :=
  fun x => (h x).dropU_iso d hf

lemma coarse_dropU :
    (h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L) =
      (c.valid_zero d hf).eval L (h.base d) (h.drop d) rfl :=
  TraySh.Map.ext <| fun x => (h x).coarse_dropU d hf

/-- Compatibility: retracting the coarse comparison gives the fine one. -/
lemma coarse_fineFull :
    ((h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L)).post
      ((h.tray d).plusRetract ha (h.tray_dry d hf)) =
        h.fineFull d hf ha :=
  TraySh.Map.ext <| fun x => (h x).coarse_fineFull d hf (ha x)

lemma coarse_fine :
    (((h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L)).post
      (((h.tray d).toTrunc L).plus (le_refl L))).post
      (((h.tray d).trunc L).plusRetract ((h.tray d).trunc_level L)
        ((h.tray_dry d hf).trunc L)) = h.fine d hf L :=
  TraySh.Map.ext <| fun x => (h x).coarse_fine d hf

/-! ### Naturality -/

section

variable {C : PLRing.{w, w}} {Q : PLRingSh.{_, z, z} Y} {E : DiffSh Q.log}
variable {c' : PLRingSh.Chart C Q} (k : E.AllowsBase c') (e : PDBase C) (le : L' ≤ L)
variable {φ : B.Hom C} (m : d.Map e φ) {f : Geom Y X} {p : P.Map Q f}
variable (hp : D.Allows E p.log) (s : c.post p = c'.pre φ)

lemma drop_nat :
    (c.post (h.drop d)).post (h.map d k e m hp s).res =
      (c'.post (k.drop e)).pre φ :=
  PLRingSh.Chart.ext <| funext fun x => (h (f x)).drop_nat d (k x) e m
    (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x)

/-- Map on U of the drops. -/
abbrev coarseU (le : L' ≤ L) (m : d.Map e φ)
    (hp : D.Allows E p.log) (s : c.post p = c'.pre φ) :
    TraySh.Map f ((h.drop_valid d).univ L) ((k.drop_valid e).univ L') :=
  (h.drop_valid d).map (k.drop_valid e) le m (h.map d k e m hp s).res
    (h.drop_nat d k e m hp s)

lemma coarseU_app (x) :
    (h.coarseU d k e le m hp s).app x =
      (h (f x)).coarseU d (k x) e le m
        (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x) := rfl

lemma coarse_nat :
    ((h.map d k e m hp s).plus le).pre (h.coarse d L) =
      (h.coarseU d k e le m hp s).post (k.coarse e L') :=
  TraySh.Map.ext <| fun x => (h (f x)).coarse_nat d (k x) e le m
    (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x)

lemma dropU_nat (v : c.Valid d) (v' : c'.Valid e) :
    (h.coarseU d k e le m hp s).pre (h.dropU d v L) =
      (v.map v' le m p s).post (k.dropU e v' L') :=
  TraySh.Map.ext <| fun x => (h (f x)).dropU_nat d (k x) e le m
    (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x)
    (v (f x)) (v' x)

lemma fineFull_nat (kf : e.π = 0) (ka : (k.tray e).At L') :
    (h.map d k e m hp s).pre (h.fineFull d hf ha) =
      ((c.valid_zero d hf).map (c'.valid_zero e kf) le m p s).post
        (k.fineFull e kf ka) :=
  TraySh.Map.ext <| fun x => (h (f x)).fineFull_nat d hf (ha (f x)) (k x) e le m
    (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x) kf (ka x)

lemma fine_nat (kf : e.π = 0) :
    ((h.map d k e m hp s).truncMap le).pre (h.fine d hf L) =
      ((c.valid_zero d hf).map (c'.valid_zero e kf) le m p s).post
        (k.fine e kf L') :=
  TraySh.Map.ext <| fun x => (h (f x)).fine_nat d hf (k x) e le m
    (p := p.stalk x) (hp x) (PLRingSh.Chart.congr_stalk s x) kf

lemma map_scal : (h.base d).scal.Maps (k.base e).scal φ.ring
    (h.map d k e m hp s).cdga.arrow :=
  TraySh.Chart.scal_nat _ m (h.map_base ..)

end

end

/-! ### Comparison -/

variable {B : PLRing.{u, u}} {P : PLRingSh.{_, u, u} X}
    {D : DiffSh P.log} {c : PLRingSh.Chart B P}
    (h : D.AllowsBase c) (d : PDBase B)
    (hf : d.π = 0) (ha : (h.tray d).At L)
    [Tray.Poincare.{u}] (good : D.GoodBase c) (safe : d.tray.Safe L)
include good safe

lemma coarse_fq : (h.coarse d L).FQ :=
  fun x => (h x).coarse_fq d (good x) safe

lemma fineFull_fq : (h.fineFull d hf ha).FQ :=
  fun x => (h x).fineFull_fq d hf (ha x) (good x) safe

lemma fine_fq : (h.fine d hf L).FQ :=
  fun x => (h x).fine_fq d hf (good x) safe

end DiffSh.AllowsBase

namespace DiffCoeffs.AllowsBase

variable {X Y : Sites J}

section

variable {B : PLRing.{u, u}} {P : PLRingCoeffs.{_, v, v} X}
    {D : DiffCoeffs P} {c : PLRingCoeffs.Chart B P}
    (h : D.AllowsBase c) (d : PDBase B)

lemma tray_safe (safe : d.tray.Safe L) : (h.tray d).Safe L :=
  (h.base d).safe safe

/-! ### Coarse -/

/-- Evaluation from U of the residue of Ω, into Ω.plus. -/
def coarse (L : ℕ∞) : ((h.drop_valid d).univ L).Hom ((h.tray d).plus L) :=
  (h.drop_valid d).eval L (h.base d) (.id _) rfl

lemma coarse_app (x) : (h.coarse d L).app x = (h x).coarse d L := rfl

lemma coarse_base :
    ((h.drop_valid d).base L).post (h.coarse d L) =
      (h.base d).post ((h.tray d).plusBase L) :=
  (h.drop_valid d).eval_base ..

lemma coarse_scal :
    ((h.drop_valid d).base L).scal.Maps
      ((h.base d).post ((h.tray d).plusBase L)).scal (.id _)
      (h.coarse d L).cdga.arrow :=
  TrayCoeffs.Chart.scal_post _ (h.coarse_base d)

lemma coarse_residue :
    (h.coarse d L).res.pre ((h.drop_valid d).residue L) =
      ((h.tray d).plusBase L).res :=
  (h.drop_valid d).eval_residue ..

/-! ### Fine -/

variable (hf : d.π = 0) (ha : (h.tray d).At L)

lemma tray_dry (hf : d.π = 0) : (h.tray d).Dry :=
  fun x => (h x).tray_dry d hf

/-- Fine evaluation into Ω itself, when bounded. -/
def fineFull (hf : d.π = 0) (ha : (h.tray d).At L) :
    ((c.valid_zero d hf).univ L).Hom (h.tray d) :=
  (c.valid_zero d hf).direct (h.base d) (h.drop d) rfl ha (h.tray_dry d hf)

lemma fineFull_app (x) :
    (h.fineFull d hf ha).app x = (h x).fineFull d hf (ha x) := rfl

lemma fineFull_base :
    ((c.valid_zero d hf).base L).post (h.fineFull d hf ha) = h.base d :=
  (c.valid_zero d hf).direct_base ..

lemma fineFull_scal :
    ((c.valid_zero d hf).base L).scal.Maps (h.base d).scal (.id _)
      (h.fineFull d hf ha).cdga.arrow :=
  TrayCoeffs.Chart.scal_post _ (h.fineFull_base d hf ha)

lemma fineFull_residue :
    (h.fineFull d hf ha).res.pre ((c.valid_zero d hf).residue L) = h.drop d :=
  (c.valid_zero d hf).direct_residue ..

/-- Fine evaluation from U into truncated Ω. -/
def fine (hf : d.π = 0) (L : ℕ∞) :
    ((c.valid_zero d hf).univ L).Hom ((h.tray d).trunc L) :=
  (c.valid_zero d hf).direct
    ((h.base d).post ((h.tray d).toTrunc L))
    ((h.drop d).post ((h.tray d).toTrunc L).res)
    (congrArg (h.base d).source.post (((h.tray d).toTrunc L).res_red))
    ((h.tray d).trunc_level L) ((h.tray_dry d hf).trunc L)

lemma fine_app (x) : (h.fine d hf L).app x = (h x).fine d hf L := rfl

lemma fine_base :
    ((c.valid_zero d hf).base L).post (h.fine d hf L) =
      (h.base d).post ((h.tray d).toTrunc L) :=
  (c.valid_zero d hf).direct_base ..

lemma fine_scal :
    ((c.valid_zero d hf).base L).scal.Maps
      ((h.base d).post ((h.tray d).toTrunc L)).scal (.id _)
      (h.fine d hf L).cdga.arrow :=
  TrayCoeffs.Chart.scal_post _ (h.fine_base d hf)

lemma fine_residue :
    (h.fine d hf L).res.pre ((c.valid_zero d hf).residue L) =
      (h.drop d).post ((h.tray d).toTrunc L).res :=
  (c.valid_zero d hf).direct_residue ..

lemma fineFull_trunc :
    (h.fineFull d hf ha).post ((h.tray d).toTrunc L) = h.fine d hf L :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).fineFull_trunc d hf (ha x)

/-! ### Fine to coarse -/

/-- U of drop, if chart valid. -/
abbrev dropU (v : c.Valid d) (L : ℕ∞) :
    (v.univ L).Hom ((h.drop_valid d).univ L) :=
  v.map (h.drop_valid d) le_rfl d.map_id (h.drop d) rfl

lemma dropU_app (v : c.Valid d) (x) :
    (h.dropU d v L).app x = (h x).dropU d (v x) L := rfl

lemma dropU_iso (hf : d.π = 0) : (h.dropU d (c.valid_zero d hf) L).IsIso :=
  fun x => (h x).dropU_iso d hf

lemma coarse_dropU :
    (h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L) =
      (c.valid_zero d hf).eval L (h.base d) (h.drop d) rfl :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).coarse_dropU d hf

/-- Compatibility: retracting the coarse comparison gives the fine one. -/
lemma coarse_fineFull :
    ((h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L)).post
      ((h.tray d).plusRetract ha (h.tray_dry d hf)) =
        h.fineFull d hf ha :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).coarse_fineFull d hf (ha x)

lemma coarse_fine :
    (((h.coarse d L).pre (h.dropU d (c.valid_zero d hf) L)).post
      (((h.tray d).toTrunc L).plus (le_refl L))).post
      (((h.tray d).trunc L).plusRetract ((h.tray d).trunc_level L)
        ((h.tray_dry d hf).trunc L)) = h.fine d hf L :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).coarse_fine d hf

/-! ### Naturality -/

section

variable {C : PLRing.{w, w}} {Q : PLRingCoeffs.{_, z, z} Y} {E : DiffCoeffs Q}
variable {c' : PLRingCoeffs.Chart C Q} (k : E.AllowsBase c') (e : PDBase C) (le : L' ≤ L)
variable {φ : B.Hom C} (m : d.Map e φ) {f : Y.Map X} {p : PLRingCoeffs.Map f P Q}
variable (hp : D.Allows E p) (s : c.post p = c'.pre φ)

lemma drop_nat :
    (c.post (h.drop d)).post (h.map d k e m hp s).res =
      (c'.post (k.drop e)).pre φ :=
  PLRingCoeffs.Chart.ext <| funext fun x => (h x).drop_nat d (k x) e m
    (hp x) (PLRingCoeffs.Chart.congr_app s x)

/-- Map on U of the drops. -/
abbrev coarseU (le : L' ≤ L) (m : d.Map e φ)
    (hp : D.Allows E p) (s : c.post p = c'.pre φ) :
    TrayCoeffs.Map f ((h.drop_valid d).univ L) ((k.drop_valid e).univ L') :=
  (h.drop_valid d).map (k.drop_valid e) le m (h.map d k e m hp s).res
    (h.drop_nat d k e m hp s)

lemma coarseU_app (x) :
    (h.coarseU d k e le m hp s).app x =
      (h x).coarseU d (k x) e le m
        (hp x) (PLRingCoeffs.Chart.congr_app s x) := rfl

lemma coarse_nat :
    ((h.map d k e m hp s).plus le).pre (h.coarse d L) =
      (h.coarseU d k e le m hp s).post (k.coarse e L') :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).coarse_nat d (k x) e le m
    (hp x) (PLRingCoeffs.Chart.congr_app s x)

lemma dropU_nat (v : c.Valid d) (v' : c'.Valid e) :
    (h.coarseU d k e le m hp s).pre (h.dropU d v L) =
      (v.map v' le m p s).post (k.dropU e v' L') :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).dropU_nat d (k x) e le m
    (hp x) (PLRingCoeffs.Chart.congr_app s x)
    (v x) (v' x)

lemma fineFull_nat (kf : e.π = 0) (ka : (k.tray e).At L') :
    (h.map d k e m hp s).pre (h.fineFull d hf ha) =
      ((c.valid_zero d hf).map (c'.valid_zero e kf) le m p s).post
        (k.fineFull e kf ka) :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).fineFull_nat d hf (ha x) (k x) e le m
    (hp x) (PLRingCoeffs.Chart.congr_app s x) kf (ka x)

lemma fine_nat (kf : e.π = 0) :
    ((h.map d k e m hp s).truncMap le).pre (h.fine d hf L) =
      ((c.valid_zero d hf).map (c'.valid_zero e kf) le m p s).post
        (k.fine e kf L') :=
  TrayCoeffs.Map.ext <| funext fun x => (h x).fine_nat d hf (k x) e le m
    (hp x) (PLRingCoeffs.Chart.congr_app s x) kf

lemma map_scal : (h.base d).scal.Maps (k.base e).scal φ.ring
    (h.map d k e m hp s).cdga.arrow :=
  TrayCoeffs.Chart.scal_nat _ m (h.map_base ..)

end

/-! ### Reindexing -/

variable (G : I ⥤ J)

lemma reindex_coarse :
    (h.coarse d L).reindex G = (h.reindex G).coarse d L := rfl

lemma reindex_fineFull :
    (h.fineFull d hf ha).reindex G =
      (h.reindex G).fineFull d hf (ha.reindex G) := rfl

lemma reindex_fine :
    (h.fine d hf L).reindex G = (h.reindex G).fine d hf L := rfl

end

/-! ### Comparison -/

variable {B : PLRing.{u, u}} {P : PLRingCoeffs.{_, u, u} X}
    {D : DiffCoeffs P} {c : PLRingCoeffs.Chart B P}
    (h : D.AllowsBase c) (d : PDBase B)
    (hf : d.π = 0) (ha : (h.tray d).At L)
    [Tray.Poincare.{u}] (good : D.GoodBase c) (safe : d.tray.Safe L)
include good safe

lemma coarse_fq : (h.coarse d L).FQ :=
  fun x => (h x).coarse_fq d (good x) safe

lemma fineFull_fq : (h.fineFull d hf ha).FQ :=
  fun x => (h x).fineFull_fq d hf (ha x) (good x) safe

lemma fine_fq : (h.fine d hf L).FQ :=
  fun x => (h x).fine_fq d hf (good x) safe

end DiffCoeffs.AllowsBase

end OAI.NumberTheory.Transcendence
