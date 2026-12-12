module

import OAI.NumberTheory.Transcendence.Deep.Frob.LiftSquare
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Omega
public import OAI.NumberTheory.Transcendence.Deep.TraySh.BaseChart
public import OAI.NumberTheory.Transcendence.Deep.Tray.PLQuotSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram

/-!
# Differential forms tray on diagrams

`DiffCoeffs.AllowsBase`: given any theory of forms D on a diagram,
and a pre-log ring chart constant for D (also assuming D's rings have log
structure with cancellation), we get a tray `h.tray d` for each PD
base structure d, with a base tray chart `h.base d`.

`incl` identifies the source. `drop` is the quotient by π.
`map` gives functoriality. Also the universal property (`lift`) when
the forms agree with relative log forms (`FullOver`).

The underlying CDGA, its maps, and scalar actions are the usual ones.

`DiffCoeffs.GoodBase`: good situation for evaluation quasi-isomorphisms
(agree with relative forms; furthermore, good coordinates on stalks).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.id Geom.comp Sites.Map.id Sites.Map.comp
  PLRingSh.Map.id PLRingSh.Map.comp PLRingSh.Chart.pre

universe u v w z w' z'

variable {J : Type*} [Category* J]
variable {B : PLRing.{u, u}} {C : PLRing.{w, w}} {C' : PLRing.{w', w'}}

lemma CDGASh.open_stupid {X : Site} (A : CDGASh X) (i : ℤ) :
    A.sheets.Open (fun p x => x ∈ (A.stalk p).stupid i) := by
  rw [Sheets.open_iff_coact]
  intro p x hx
  refine (A.stalk p).stupid_induction hx ?_ ?_
  · intro j hj x hx
    exact ((A.open_deg j).coact hx).mono (fun q _ h => (A.stalk q).deg_le_stupid hj h)
  · intro x y hx hy
    rw [Sheets.coact_add]
    exact hx.map₂ hy (f := fun _ => (· + ·)) (fun _ _ _ => add_mem)

lemma Diff.AllowsBase.drop_quot {P : PLRing.{v, v}} {D : Diff P.log} {c : B.Hom P}
    (h : D.AllowsBase c) (d : PDBase B) :
    (h.drop d).IsQuot (Ideal.span {c.ring d.π}) where
  surj := h.drop_surjective d
  ker := Ideal.ext fun _ => (h.drop_zero d).trans Ideal.mem_span_singleton.symm
  strict := h.drop_strict d
  isLog := (h.tray d).res_isLog

namespace DiffSh

variable {X : Site} {Y : Site} {Z : Site}
variable {P : PLRingSh.{_, v, v} X} {Q : PLRingSh.{_, z, z} Y} {R : PLRingSh.{_, z', z'} Z}
variable {D : DiffSh P.log} {E : DiffSh Q.log} {F : DiffSh R.log}
variable {c : PLRingSh.Chart B P} {c' : PLRingSh.Chart C Q} {c'' : PLRingSh.Chart C' R}
variable {f : Geom Y X} {g : Geom Z Y}

@[implicit_reducible] def AllowsBase (D : DiffSh P.log) (c : PLRingSh.Chart B P) : Prop :=
  ∀ x, (D.stalk x).AllowsBase (c.stalk x)

abbrev FullOver (D : DiffSh P.log) (c : PLRingSh.Chart B P) : Prop :=
  ∀ x, (D.stalk x).FullOver (c.stalk x)

namespace AllowsBase

variable (h : D.AllowsBase c) (d : PDBase B)

lemma open_F (i : ℕ) :
    D.cdga.sheets.Open (fun p x => x ∈ ((h p).tray d).F i) := by
  rw [Sheets.open_iff_coact]
  intro p x hx
  obtain ⟨y, hy, z, rfl⟩ := ((h p).mem_F d).mp hx
  have m : D.cdga.sheets.Map₂ D.cdga.sheets D.cdga.sheets
      (fun q y z => y + (D.stalk q).of ((c.stalk q).ring d.π) * z) :=
    fun _ _ _ hy hz => hy.add ((D.map_of (c.global_ring d.π _)).mul hz)
  rw [m.coact]
  exact ((D.cdga.open_stupid i).coact hy).map₂ (Site.G.pred_true _)
    (fun q y z hy _ => ((h q).mem_F d).mpr ⟨y, hy, z, rfl⟩)

lemma open_J :
    D.cdga.deg0.sheets.Open (fun p x => x ∈ ((h p).tray d).J) :=
  (h.open_F d 1).preimage (D.cdga.map_piece_val 0)

lemma map_pd (n : ℕ) :
    (h.open_J d).sub.Map D.cdga.deg0.sheets (fun p x => ((h p).tray d).pd n x.val) := by
  let a (x) (p) : D.cdga.deg0.stalk p := (D.stalk p).base ((c.stalk p).ring x)
  have ga (x) : D.cdga.deg0.sheets.Global (a x) := D.base.good.global (c.global_ring x)
  have m (p) : a d.π p ∈ ((h p).tray d).J := ((h p).mem_J d).mpr dvd_rfl
  have u : D.cdga.deg0.sheets.Map (h.open_J d).sub
      (fun p x => ⟨x * a d.π p, Ideal.mul_mem_left _ _ (m p)⟩) :=
    fun _ _ hs => hs.mul (ga d.π _)
  refine u.of_surjective ?_ ?_
  · rintro p ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (D.stalk p).base.surjective x
    obtain ⟨y, rfl⟩ := ((h p).mem_J d).mp hx
    exact ⟨(D.stalk p).base y, Subtype.ext ((mul_comm ..).trans (map_mul _ _ _).symm)⟩
  · intro _ s hs
    refine ((hs.pow n).mul (ga (d.pd.coeff n) _)).congr (fun p x => ?_)
    exact (congrArg (s p x ^ n * ·) ((h p).dpow_π d n)).symm.trans
      (((h p).tray d).pd.dpow_mul (m p)).symm

/-- The tray of forms. -/
@[implicit_reducible]
def tray : TraySh X where
  stalk p := (h p).tray d
  sheets := D.cdga.sheets
  additive := D.cdga.additive
  hasMul := D.cdga.hasMul
  open_deg := D.cdga.open_deg
  map_sign := D.cdga.map_sign
  map_d := D.cdga.map_d
  open_F := h.open_F d
  good_pd n {_} s hs m := h.map_pd d n (s := fun p x => ⟨s p x, m p x⟩) hs
  mon := P.log.sheets
  mon_hasMul := P.log.hasMul
  map_α := D.map_of.comp P.log.good
  map_dlog := D.map_Dlog

lemma tray_cdga : (h.tray d).cdga = D.cdga := rfl

lemma tray_stalk (x) : (h.tray d).stalk x = (h x).tray d := rfl

/-- Base chart. -/
def base : TraySh.Chart d.tray (h.tray d) where
  stalk x := (h x).base d
  global_f a := D.map_of.global (c.global_ring a)
  global_map := c.global_map

lemma base_stalk (x) : (h.base d).stalk x = (h x).base d := rfl

include h in
lemma over : D.Over c.sections.ring :=
  fun x p => (h p).dx x

lemma base_scal : (h.base d).scal = h.over.constMap := rfl

/-- Identify P with the source. -/
def incl : P.Hom (h.tray d).src :=
  .ofVertical (fun x => (h x).incl d) D.base.good (.id _)

lemma incl_stalk (x) : (h.incl d).stalk x = (h x).incl d := rfl

lemma incl_iso : (h.incl d).IsIso := fun x => (h x).incl_iso d

lemma base_source : (h.base d).source = c.post (h.incl d) := rfl

/-- Residue quotient. -/
def drop : P.Hom (h.tray d).res := (h.incl d).post (h.tray d).red

lemma drop_stalk (x) : (h.drop d).stalk x = (h x).drop d := rfl

lemma drop_quot : (h.drop d).IsQuot
    (fun p => Ideal.span {(c.stalk p).ring d.π}) :=
  fun x => (h x).drop_quot d

lemma drop_iso (hf : d.π = 0) : (h.drop d).IsIso := fun x => (h x).drop_iso d hf

lemma base_res : (h.base d).res.pre d.drop = c.post (h.drop d) :=
  (h.base d).res_drop

lemma drop_valid : (c.post (h.drop d)).Valid d :=
  (h.base d).valid

/-! ### Mapping out -/

section

variable {T : TraySh Y}

lemma hom_ext {φ ψ : TraySh.Map f (h.tray d) T}
    (e : φ.src.pre (h.incl d) = ψ.src.pre (h.incl d)) : φ = ψ :=
  TraySh.Map.ext (fun x =>
    (h (f x)).hom_ext d (PLRingSh.Map.congr_stalk e x))

lemma arrow_ext {φ ψ : (h.tray d).Arrow T}
    (e : φ.src.comp (h.incl d).arrow = ψ.src.comp (h.incl d).arrow) :
    φ = ψ := by
  rcases φ with ⟨f, φ⟩
  rcases ψ with ⟨g, ψ⟩
  change φ.src.arrow.comp _ = ψ.src.arrow.comp _ at e
  rw [← PLRingSh.Map.pre_arrow, ← PLRingSh.Map.pre_arrow] at e
  have : f = g := congrArg PLRingSh.Arrow.base e
  subst g
  exact congrArg TraySh.Map.arrow (h.hom_ext d (PLRingSh.Map.arrow_injective e))

lemma comp_base {φ : TraySh.Map f (h.tray d) T}
    {b : TraySh.Chart d.tray T} {v : P.Map T.src f}
    (m : φ.src.pre (h.incl d) = v) (w : c.post v = b.source) :
    (h.base d).post φ = b := by
  apply TraySh.Chart.source_ext
  change c.post (φ.src.pre (h.incl d)) = _
  rw [m, w]

section

variable (v : P.Map T.src f)
variable (φ : ∀ x, ((h (f x)).tray d).Hom (T.stalk x))
variable (e : ∀ x, (φ x).src.comp ((h (f x)).incl d) = v.stalk x)

/-- Construct map from components. -/
def mkMap (e : ∀ x, (φ x).src.comp ((h (f x)).incl d) = v.stalk x) :
    TraySh.Map f (h.tray d) T where
  app := φ
  map := D.map_of_generators (T := T.cdga) (fun x => (φ x).toCDGA)
    (fun _ _ hs => (T.map_src (v.ring.good hs)).congr (fun x _ =>
      congrArg GA.Piece.val (PLRing.Hom.congr_ring (e x).symm _)))
    (fun _ _ hs => (T.map_dlog (v.log.good hs)).congr (fun x _ =>
      (congrArg _ (PLRing.Hom.congr_map (e x).symm _)).trans ((φ x).map_dlog _).symm))
  map_mon := fun _ _ hs => (v.log.good hs).congr (fun x _ =>
    PLRing.Hom.congr_map (e x).symm _)

lemma mkMap_app (x) : (h.mkMap d v φ e).app x = φ x := rfl

lemma mkMap_incl : (h.mkMap d v φ e).src.pre (h.incl d) = v :=
  PLRingSh.Map.ext_stalk e

end

variable (b : TraySh.Chart d.tray T) (v : P.Map T.src f)
  (hf : D.FullOver c) (w : c.post v = b.source)

/-- Universal property. -/
def lift (hf : D.FullOver c) (w : c.post v = b.source) :
    TraySh.Map f (h.tray d) T :=
  h.mkMap d v
    (fun x => (h (f x)).lift d (b.stalk x) (v.stalk x) (hf (f x))
        (PLRingSh.Chart.congr_stalk w x))
    (fun _ => Diff.AllowsBase.lift_incl ..)

lemma lift_app (x) :
    (h.lift d b v hf w).app x =
      (h (f x)).lift d (b.stalk x) (v.stalk x) (hf (f x))
        (PLRingSh.Chart.congr_stalk w x) := rfl

lemma lift_incl :
    (h.lift d b v hf w).src.pre (h.incl d) = v :=
  mkMap_incl ..

lemma lift_base : (h.base d).post (h.lift d b v hf w) = b :=
  h.comp_base d (h.lift_incl ..) w

end

/-! ### Functoriality -/

variable (k : E.AllowsBase c') (e : PDBase C)
  {φ : B.Hom C} (m : d.Map e φ)
  {u : P.Map Q f} (hu : D.Allows E u.log)
  (w : c.post u = c'.pre φ)

/-- Functoriality. -/
def map (w : c.post u = c'.pre φ) :
    TraySh.Map f (h.tray d) (k.tray e) :=
  h.mkMap d (u.post (k.incl e))
    (fun x => (h (f x)).map d (k x) e m (u := u.stalk x) (hu x)
        (PLRingSh.Chart.congr_stalk w x))
    (fun _ => Diff.AllowsBase.map_incl ..)

lemma map_app (x) :
    (h.map d k e m hu w).app x =
      (h (f x)).map d (k x) e m (u := u.stalk x) (hu x)
        (PLRingSh.Chart.congr_stalk w x) := rfl

lemma map_cdga : (h.map d k e m hu w).cdga = hu.map := rfl

lemma map_incl :
    (h.map d k e m hu w).src.pre (h.incl d) = u.post (k.incl e) :=
  mkMap_incl ..

lemma map_base :
    (h.base d).post (h.map d k e m hu w) = (k.base e).pre (d.trayMap e φ m) :=
  TraySh.Chart.ext (funext fun x => (h (f x)).map_base d (k x) e m (u := u.stalk x)
    (hu x) (PLRingSh.Chart.congr_stalk w x))

lemma map_drop :
    (h.map d k e m hu w).res.pre (h.drop d) = u.post (k.drop e) :=
  PLRingSh.Map.ext_stalk (fun x => (h (f x)).map_drop d (k x) e m (u := u.stalk x)
    (hu x) (PLRingSh.Chart.congr_stalk w x))

lemma map_incl_arrow :
    (h.map d k e m hu w).arrow.src.comp (h.incl d).arrow = (k.incl e).arrow.comp u.arrow := by
  rw [TraySh.Map.arrow_src, ← PLRingSh.Map.pre_arrow, ← PLRingSh.Map.post_arrow, map_incl]

lemma map_drop_arrow :
    (h.map d k e m hu w).arrow.res.comp (h.drop d).arrow = (k.drop e).arrow.comp u.arrow := by
  rw [TraySh.Map.arrow_res, ← PLRingSh.Map.pre_arrow, ← PLRingSh.Map.post_arrow, map_drop]

lemma map_congr {φ' : B.Hom C} (m' : d.Map e φ')
    {f' : Geom Y X} {u' : P.Map Q f'}
    (hu' : D.Allows E u'.log) (w' : c.post u' = c'.pre φ')
    (z : u.arrow = u'.arrow) :
    (h.map d k e m hu w).arrow = (h.map d k e m' hu' w').arrow :=
  h.arrow_ext d (by rw [map_incl_arrow, map_incl_arrow, z])

set_option backward.isDefEq.respectTransparency false in
lemma map_id :
    h.map d h d d.map_id (u := .id _) (.id _) rfl = .id _ :=
  h.hom_ext d (by rw [map_incl]; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma map_comp (k' : F.AllowsBase c'') (e' : PDBase C')
    {ψ : C.Hom C'} (n : e.Map e' ψ)
    {u' : Q.Map R g} (hu' : E.Allows F u'.log)
    (w' : c'.post u' = c''.pre ψ) :
    (k.map e k' e' n hu' w').comp (h.map d k e m hu w) =
      h.map d k' e' (n.mapComp m) (u := u'.comp u) (hu'.comp hu) (by
        rw [← PLRingSh.Chart.post_post, w, ← PLRingSh.Chart.post_pre, w',
            PLRingSh.Chart.pre_pre]) := by
  rw [← TraySh.Map.arrow_inj, TraySh.Map.comp_arrow]
  apply h.arrow_ext d
  rw [TraySh.Arrow.comp_src, PLRingSh.Arrow.comp_assoc, map_incl_arrow,
      ← PLRingSh.Arrow.comp_assoc, map_incl_arrow, map_incl_arrow,
      PLRingSh.Arrow.comp_assoc, PLRingSh.Map.comp_arrow]

end AllowsBase
end DiffSh

namespace DiffCoeffs

variable {X : Sites J} {Y : Sites J} {Z : Sites J}
variable {P : PLRingCoeffs.{_, v, v} X} {Q : PLRingCoeffs.{_, z, z} Y}
  {R : PLRingCoeffs.{_, z', z'} Z}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q} {F : DiffCoeffs R}
variable {c : PLRingCoeffs.Chart B P} {c' : PLRingCoeffs.Chart C Q} {c'' : PLRingCoeffs.Chart C' R}
variable {f : Y.Map X} {g : Z.Map Y}

@[implicit_reducible] def AllowsBase (D : DiffCoeffs P) (c : PLRingCoeffs.Chart B P) : Prop :=
  ∀ x, (D.obj x).AllowsBase (c.app x)

abbrev FullOver (D : DiffCoeffs P) (c : PLRingCoeffs.Chart B P) : Prop :=
  ∀ x, (D.obj x).FullOver (c.app x)

namespace AllowsBase

variable (h : D.AllowsBase c) (d : PDBase B)

set_option backward.isDefEq.respectTransparency false in
/-- The tray of forms. -/
@[implicit_reducible]
def tray : TrayCoeffs X where
  obj i := (h i).tray d
  move {i j} g := (h j).map d (h i) d d.map_id (D.move g) (c.naturality g)
  move_id i := by
    apply (h i).arrow_ext d
    rw [DiffSh.AllowsBase.map_incl_arrow, P.move_id, PLRingSh.Arrow.comp_id,
        TraySh.Arrow.id_src, PLRingSh.Arrow.id_comp]
  move_comp {_ _ k} f g := by
    apply (h k).arrow_ext d
    rw [DiffSh.AllowsBase.map_incl_arrow, P.move_comp, TraySh.Arrow.comp_src]
    rw [PLRingSh.Arrow.comp_assoc _ _ ((h k).incl d).arrow, DiffSh.AllowsBase.map_incl_arrow,
        ← PLRingSh.Arrow.comp_assoc (TraySh.Arrow.src _), DiffSh.AllowsBase.map_incl_arrow,
        PLRingSh.Arrow.comp_assoc]

lemma tray_move {i j} (g : i ⟶ j) :
    (h.tray d).move g = (h j).map d (h i) d d.map_id (D.move g) (c.naturality g) := rfl

lemma tray_cdga : (h.tray d).cdga = D.cdga := rfl

lemma tray_obj (x) : (h.tray d).obj x = (h x).tray d := rfl

/-- Base chart. -/
def base : TrayCoeffs.Chart d.tray (h.tray d) where
  app x := (h x).base d
  naturality {i j} g := (h j).map_base d (h i) d d.map_id (D.move g) (c.naturality g)

lemma base_app (x) : (h.base d).app x = (h x).base d := rfl

include h in
lemma over : D.Over (fun i => (c.app i).sections.ring) :=
  ⟨fun i => (h i).over, fun g r => congrArg (fun a => a.sections.ring r) (c.naturality g)⟩

lemma base_scal : (h.base d).scal = h.over.constMap := rfl

/-- Identify P with the source. -/
def incl : P.Hom (h.tray d).src where
  app x := (h x).incl d
  naturality {i j} g := (h j).map_incl_arrow d (h i) d d.map_id (D.move g) (c.naturality g)

lemma incl_app (x) : (h.incl d).app x = (h x).incl d := rfl

lemma incl_iso : (h.incl d).IsIso := fun x => (h x).incl_iso d

lemma base_source : (h.base d).source = c.post (h.incl d) := rfl

/-- Residue quotient. -/
def drop : P.Hom (h.tray d).res := (h.incl d).post (h.tray d).red

lemma drop_app (x) : (h.drop d).app x = (h x).drop d := rfl

lemma drop_quot : (h.drop d).IsQuot
    (fun i p => Ideal.span {((c.app i).stalk p).ring d.π}) :=
  fun x => (h x).drop_quot d

lemma drop_iso (hf : d.π = 0) : (h.drop d).IsIso := fun x => (h x).drop_iso d hf

lemma base_res : (h.base d).res.pre d.drop = c.post (h.drop d) :=
  (h.base d).res_drop

lemma drop_valid : (c.post (h.drop d)).Valid d :=
  (h.base d).valid

/-! ### Mapping out -/

section

variable {T : TrayCoeffs Y}

lemma hom_ext {φ ψ : TrayCoeffs.Map f (h.tray d) T}
    (e : φ.src.pre (h.incl d) = ψ.src.pre (h.incl d)) : φ = ψ :=
  TrayCoeffs.Map.ext (funext (fun x =>
    (h x).hom_ext d (PLRingCoeffs.Map.congr_app e x)))

lemma arrow_ext {φ ψ : (h.tray d).Arrow T}
    (e : φ.src.comp (h.incl d).arrow = ψ.src.comp (h.incl d).arrow) :
    φ = ψ := by
  exact TrayCoeffs.Arrow.ext (funext fun i => (h i).arrow_ext d
    (congrFun (congrArg PLRingCoeffs.Arrow.app e) i))

lemma comp_base {φ : TrayCoeffs.Map f (h.tray d) T}
    {b : TrayCoeffs.Chart d.tray T} {v : PLRingCoeffs.Map f P T.src}
    (m : φ.src.pre (h.incl d) = v) (w : c.post v = b.source) :
    (h.base d).post φ = b := by
  apply TrayCoeffs.Chart.source_ext
  change c.post (φ.src.pre (h.incl d)) = _
  rw [m, w]

section

variable (v : PLRingCoeffs.Map f P T.src)
variable (φ : ∀ x, TraySh.Map (f.app x) ((h x).tray d) (T.obj x))
variable (e : ∀ x, (φ x).src.pre ((h x).incl d) = v.app x)

/-- Construct map from components. -/
def mkMap (e : ∀ x, (φ x).src.pre ((h x).incl d) = v.app x) :
    TrayCoeffs.Map f (h.tray d) T where
  app := φ
  naturality {i j} g := by
    apply (h j).arrow_ext d
    have m (x) : (φ x).arrow.src.comp ((h.incl d).app x).arrow = (v.app x).arrow := by
      rw [TraySh.Map.arrow_src, ← PLRingSh.Map.pre_arrow]
      exact congrArg PLRingSh.Map.arrow (e x)
    rw [TraySh.Arrow.comp_src, PLRingSh.Arrow.comp_assoc,
        TraySh.Arrow.comp_src, PLRingSh.Arrow.comp_assoc]
    change (T.src.move g).arrow.comp ((φ j).arrow.src.comp ((h.incl d).app j).arrow) =
      (φ i).arrow.src.comp (((h.tray d).src.move g).arrow.comp ((h.incl d).app j).arrow)
    rw [m, (h.incl d).naturality, ← PLRingSh.Arrow.comp_assoc, m, v.naturality]

lemma mkMap_app (x) : (h.mkMap d v φ e).app x = φ x := rfl

lemma mkMap_incl : (h.mkMap d v φ e).src.pre (h.incl d) = v :=
  PLRingCoeffs.Map.ext (funext e)

end

variable (b : TrayCoeffs.Chart d.tray T) (v : PLRingCoeffs.Map f P T.src)
  (hf : D.FullOver c) (w : c.post v = b.source)

/-- Universal property. -/
def lift (hf : D.FullOver c) (w : c.post v = b.source) :
    TrayCoeffs.Map f (h.tray d) T :=
  h.mkMap d v
    (fun x => (h x).lift d (b.app x) (v.app x) (hf x)
        (PLRingCoeffs.Chart.congr_app w x))
    (fun _ => DiffSh.AllowsBase.lift_incl ..)

lemma lift_app (x) :
    (h.lift d b v hf w).app x =
      (h x).lift d (b.app x) (v.app x) (hf x)
        (PLRingCoeffs.Chart.congr_app w x) := rfl

lemma lift_incl :
    (h.lift d b v hf w).src.pre (h.incl d) = v :=
  mkMap_incl ..

lemma lift_base : (h.base d).post (h.lift d b v hf w) = b :=
  h.comp_base d (h.lift_incl ..) w

end

/-! ### Functoriality -/

variable (k : E.AllowsBase c') (e : PDBase C)
  {φ : B.Hom C} (m : d.Map e φ)
  {u : PLRingCoeffs.Map f P Q} (hu : D.Allows E u)
  (w : c.post u = c'.pre φ)

/-- Functoriality. -/
def map (w : c.post u = c'.pre φ) :
    TrayCoeffs.Map f (h.tray d) (k.tray e) :=
  h.mkMap d (u.post (k.incl e))
    (fun x => (h x).map d (k x) e m (hu x)
        (PLRingCoeffs.Chart.congr_app w x))
    (fun _ => DiffSh.AllowsBase.map_incl ..)

lemma map_app (x) :
    (h.map d k e m hu w).app x =
      (h x).map d (k x) e m (hu x)
        (PLRingCoeffs.Chart.congr_app w x) := rfl

lemma map_cdga : (h.map d k e m hu w).cdga = hu.map := rfl

lemma map_incl :
    (h.map d k e m hu w).src.pre (h.incl d) = u.post (k.incl e) :=
  mkMap_incl ..

lemma map_base :
    (h.base d).post (h.map d k e m hu w) = (k.base e).pre (d.trayMap e φ m) :=
  TrayCoeffs.Chart.ext (funext fun x => (h x).map_base d (k x) e m (u := u.app x)
    (hu x) (PLRingCoeffs.Chart.congr_app w x))

lemma map_drop :
    (h.map d k e m hu w).res.pre (h.drop d) = u.post (k.drop e) :=
  PLRingCoeffs.Map.ext (funext (fun x => (h x).map_drop d (k x) e m (u := u.app x)
    (hu x) (PLRingCoeffs.Chart.congr_app w x)))

lemma map_incl_arrow :
    (h.map d k e m hu w).arrow.src.comp (h.incl d).arrow = (k.incl e).arrow.comp u.arrow := by
  rw [TrayCoeffs.Map.arrow_src, ← PLRingCoeffs.Map.pre_arrow, ← PLRingCoeffs.Map.post_arrow,
    map_incl]

lemma map_drop_arrow :
    (h.map d k e m hu w).arrow.res.comp (h.drop d).arrow = (k.drop e).arrow.comp u.arrow := by
  rw [TrayCoeffs.Map.arrow_res, ← PLRingCoeffs.Map.pre_arrow, ← PLRingCoeffs.Map.post_arrow,
    map_drop]

lemma map_congr {φ' : B.Hom C} (m' : d.Map e φ')
    {f' : Y.Map X} {u' : PLRingCoeffs.Map f' P Q}
    (hu' : D.Allows E u') (w' : c.post u' = c'.pre φ')
    (z : u.arrow = u'.arrow) :
    (h.map d k e m hu w).arrow = (h.map d k e m' hu' w').arrow :=
  h.arrow_ext d (by rw [map_incl_arrow, map_incl_arrow, z])

set_option backward.isDefEq.respectTransparency false in
lemma map_id :
    h.map d h d d.map_id (u := .id _) (.id _) rfl = .id _ :=
  h.hom_ext d (by rw [map_incl]; rfl)

set_option backward.isDefEq.respectTransparency false in
lemma map_comp (k' : F.AllowsBase c'') (e' : PDBase C')
    {ψ : C.Hom C'} (n : e.Map e' ψ)
    {u' : PLRingCoeffs.Map g Q R} (hu' : E.Allows F u')
    (w' : c'.post u' = c''.pre ψ) :
    (k.map e k' e' n hu' w').comp (h.map d k e m hu w) =
      h.map d k' e' (n.mapComp m) (u := u'.comp u) (hu'.comp hu) (by
        rw [← PLRingCoeffs.Chart.post_post, w, ← PLRingCoeffs.Chart.post_pre, w',
            PLRingCoeffs.Chart.pre_pre]) := by
  rw [← TrayCoeffs.Map.arrow_inj, TrayCoeffs.Map.comp_arrow]
  apply h.arrow_ext d
  rw [TrayCoeffs.Arrow.comp_src, PLRingCoeffs.Arrow.comp_assoc, map_incl_arrow,
      ← PLRingCoeffs.Arrow.comp_assoc, map_incl_arrow, map_incl_arrow,
      PLRingCoeffs.Arrow.comp_assoc, PLRingCoeffs.Map.comp_arrow]

/-! ### Reindexing -/

variable {I : Type*} [Category* I]

include h in
lemma reindex (G : I ⥤ J) :
    (D.reindex G).AllowsBase (c.reindex G) :=
  fun x => h (G.obj x)

lemma tray_reindex (G : I ⥤ J) :
    (h.reindex G).tray d = (h.tray d).reindex G := rfl

lemma incl_reindex (G : I ⥤ J) :
    (h.reindex G).incl d = (h.incl d).reindex G := rfl

lemma base_reindex (G : I ⥤ J) :
    (h.reindex G).base d = (h.base d).reindex G := rfl

lemma drop_reindex (G : I ⥤ J) :
    (h.reindex G).drop d = (h.drop d).reindex G := rfl

lemma map_reindex (G : I ⥤ J) :
    (h.reindex G).map d (k.reindex G) e m (hu.reindex G)
      (congrArg (fun a => a.reindex G) w) = (h.map d k e m hu w).reindex G := rfl

lemma map_preMap {G H : I ⥤ J} (η : G ⟶ H) :
    (h.reindex H).map d (h.reindex G) d d.map_id (D.preMap η)
      (c.reindex_preMap η) = (h.tray d).preMap η := rfl

end AllowsBase
end DiffCoeffs

/-! ## Relative forms; good coordinates; étale changes -/

namespace Diff

variable {P : PLRing.{v, v}} {D : Diff P.log} {c : B.Hom P}

structure GoodBase (D : Diff P.log) (c : B.Hom P) : Prop where
  allowsBase : D.AllowsBase c
  full : D.FullOver c
  coord : PLRing.Hom.HasCoord.{v} c

lemma goodBase_rel (c : B.Hom P) (hp : P.log.IsLog) (hk : IsCancelMul P.M)
    (hc : PLRing.Hom.HasCoord.{v} c) :
    (rel c.log).GoodBase c :=
  ⟨allowsBase_rel c hp hk, .id _, hc⟩

lemma AllowsBase.pre (h : D.AllowsBase c) (ψ : C.Hom B) :
    D.AllowsBase (c.comp ψ) :=
  ⟨h.isLog, h.cancel, fun _ => h.dx _, fun _ => h.dlog _⟩

lemma FullOver.pre (h : D.FullOver c) {ψ : C.Hom B}
    (he : PLRing.Hom.IsEt.{u} ψ) (hb : IsCancelMul B.M) :
    D.FullOver (c.comp ψ) :=
  (he.allows hb c).comp h

lemma GoodBase.pre {B' : PLRing.{v, v}} {c₀ : B'.Hom P} (h : D.GoodBase c₀) {ψ : C.Hom B'}
    (he : PLRing.Hom.IsEt.{v} ψ) (hb : IsCancelMul B'.M) :
    D.GoodBase (c₀.comp ψ) :=
  ⟨h.allowsBase.pre ψ, h.full.pre he hb, h.coord.comp he.hasCoord⟩

end Diff

section

variable {X : Site} {Y : Site} {f : Geom Y X}
variable {P : PLRingSh.{_, v, v} X} {Q : PLRingSh.{_, z, z} Y}
variable {c : PLRingSh.Chart B P} {c' : PLRingSh.Chart C Q}
variable {D : DiffSh P.log} {E : DiffSh Q.log} {φ : B.Hom C}

namespace PLRingSh.Chart

/-- Differential forms relative to a constant base. -/
@[implicit_reducible]
def baseDiff (c : Chart B P) : DiffSh P.log :=
  .rel c.toMap.log

lemma baseDiff_stalk (x) :
    c.baseDiff.stalk x = Diff.rel (c.stalk x).log := rfl

lemma baseDiff_full (c : Chart B P) : c.baseDiff.FullOver c :=
  fun _ => .id _

lemma baseDiff_allows (c : Chart B P) (hp : P.log.IsLog)
    (hk : ∀ p, IsCancelMul (P.stalk p).M) :
    c.baseDiff.AllowsBase c :=
  fun p => Diff.allowsBase_rel _ (hp p) (hk p)

lemma square {B : PLRing} {C : PLRing} {P : PLRingSh X} {Q : PLRingSh Y}
    (c : Chart B P) {c' : Chart C Q} {φ : B.Hom C}
    {u : P.Map Q f} (w : c.post u = c'.pre φ) :
    u.arrow.comp c.toMap.arrow = c'.toMap.arrow.comp (Map.const f φ).arrow := by
  rw [← Map.pre_arrow, ← Map.post_arrow, Map.arrow_inj]
  exact Map.ext_stalk (congr_stalk w)

lemma baseDiff_square {u : P.Map Q f} (w : c.post u = c'.pre φ) :
    c.baseDiff.Allows c'.baseDiff u.log :=
  DiffSh.allows_rel_square (c.square w)

end PLRingSh.Chart

namespace DiffSh

lemma AllowsBase.allows (h : D.AllowsBase c) :
    c.baseDiff.Allows D (.id _) :=
  fun x => (h x).allows

lemma FullOver.allows (h : D.FullOver c) :
    D.Allows c.baseDiff (.id _) := h

lemma FullOver.square {u : P.Map Q f}
    (h : D.FullOver c) (k : E.AllowsBase c') (w : c.post u = c'.pre φ) :
    D.Allows E u.log :=
  fun x => ((k x).allows.comp ((PLRingSh.Chart.baseDiff_square w x).comp (h _)))

/-- Good situation for evaluation quasi-isomorphisms. -/
@[implicit_reducible]
def GoodBase (D : DiffSh P.log) (c : PLRingSh.Chart B P) : Prop :=
  ∀ x, (D.stalk x).GoodBase (c.stalk x)

lemma GoodBase.allowsBase (h : D.GoodBase c) : D.AllowsBase c := fun x => (h x).allowsBase

lemma GoodBase.full (h : D.GoodBase c) : D.FullOver c := fun x => (h x).full

lemma AllowsBase.pre (h : D.AllowsBase c) (ψ : C.Hom B) :
    D.AllowsBase (c.pre ψ) :=
  fun x => (h x).pre ψ

variable {B' : PLRing.{v, v}} {c₀ : PLRingSh.Chart B' P} {ψ : C.Hom B'}

lemma FullOver.pre (h : D.FullOver c₀) (he : PLRing.Hom.IsEt.{v} ψ) (hb : IsCancelMul B'.M) :
    D.FullOver (c₀.pre ψ) :=
  fun x => (h x).pre he hb

lemma GoodBase.pre (h : D.GoodBase c₀) (he : PLRing.Hom.IsEt.{v} ψ) (hb : IsCancelMul B'.M) :
    D.GoodBase (c₀.pre ψ) :=
  fun x => (h x).pre he hb

end DiffSh
end

section

variable {X : Sites J} {Y : Sites J} {f : Y.Map X}
variable {P : PLRingCoeffs.{_, v, v} X} {Q : PLRingCoeffs.{_, z, z} Y}
variable {c : PLRingCoeffs.Chart B P} {c' : PLRingCoeffs.Chart C Q}
variable {D : DiffCoeffs P} {E : DiffCoeffs Q} {φ : B.Hom C}

namespace PLRingCoeffs.Chart

/-- Differential forms relative to a constant base. -/
@[implicit_reducible]
def baseDiff (c : Chart B P) : DiffCoeffs P :=
  .rel c.toMap

lemma baseDiff_obj (x) :
    c.baseDiff.obj x = (c.app x).baseDiff := rfl

lemma baseDiff_full (c : Chart B P) : c.baseDiff.FullOver c :=
  fun _ _ => .id _

lemma baseDiff_allows (c : Chart B P) (hp : ∀ i, (P.obj i).log.IsLog)
    (hk : ∀ i p, IsCancelMul ((P.obj i).stalk p).M) :
    c.baseDiff.AllowsBase c :=
  fun i => (c.app i).baseDiff_allows (hp i) (hk i)

lemma baseDiff_square {u : Map f P Q} (w : c.post u = c'.pre φ) :
    c.baseDiff.Allows c'.baseDiff u :=
  DiffCoeffs.allows_rel_square (c.square w)

end PLRingCoeffs.Chart

namespace DiffCoeffs

lemma AllowsBase.allows (h : D.AllowsBase c) :
    c.baseDiff.Allows D (.id _) :=
  fun x => (h x).allows

lemma FullOver.allows (h : D.FullOver c) :
    D.Allows c.baseDiff (.id _) := h

lemma FullOver.square {u : PLRingCoeffs.Map f P Q}
    (h : D.FullOver c) (k : E.AllowsBase c') (w : c.post u = c'.pre φ) :
    D.Allows E u :=
  fun x => (h x).square (k x) (PLRingCoeffs.Chart.congr_app w x)

/-- Good situation for evaluation quasi-isomorphisms. -/
@[implicit_reducible]
def GoodBase (D : DiffCoeffs P) (c : PLRingCoeffs.Chart B P) : Prop :=
  ∀ x, (D.obj x).GoodBase (c.app x)

lemma GoodBase.allowsBase (h : D.GoodBase c) : D.AllowsBase c := fun x => (h x).allowsBase

lemma GoodBase.full (h : D.GoodBase c) : D.FullOver c := fun x => (h x).full

lemma AllowsBase.pre (h : D.AllowsBase c) (ψ : C.Hom B) :
    D.AllowsBase (c.pre ψ) :=
  fun x => (h x).pre ψ

variable {B' : PLRing.{v, v}} {c₀ : PLRingCoeffs.Chart B' P} {ψ : C.Hom B'}

lemma FullOver.pre (h : D.FullOver c₀) (he : PLRing.Hom.IsEt.{v} ψ) (hb : IsCancelMul B'.M) :
    D.FullOver (c₀.pre ψ) :=
  fun x => (h x).pre he hb

lemma GoodBase.pre (h : D.GoodBase c₀) (he : PLRing.Hom.IsEt.{v} ψ) (hb : IsCancelMul B'.M) :
    D.GoodBase (c₀.pre ψ) :=
  fun x => (h x).pre he hb

variable {I : Type*} [Category* I]

lemma GoodBase.reindex (h : D.GoodBase c) (G : I ⥤ J) :
    (D.reindex G).GoodBase (c.reindex G) := fun i => h (G.obj i)

lemma FullOver.reindex (h : D.FullOver c) (G : I ⥤ J) :
    (D.reindex G).FullOver (c.reindex G) := fun i => h (G.obj i)

end DiffCoeffs
end

end OAI.NumberTheory.Transcendence
