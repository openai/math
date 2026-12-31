module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Aligned leases
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

open Supply Emission PIT XP Keel Lab DG Probe Teller _root_.Filter
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {b : x.Buttons} {n : ℕ → ℕ} (P : Pawn x U F m p)

variable [Serre.Available.{0}]
open _root_.CategoryTheory

namespace Fits

variable {P} (h : P.Fits b n) {v w : P.scene.seed.Obj}

/-- Even at the earlier extra fee step. -/
def pinEdge (h : P.Fits b n) (j d) (e : P.scene.seed.edge v w) :
    (P.row j).seeds.edge (P.pin j d v) (P.pin j d w) :=
  match e with
  | .horizontal e _ => .horizontal e _
  | .vertical _ e => .vertical _ ⟨by
      change (P.row j).edict.head.eff (P.ρ j (P.yaw j d _) - P.ρ j (P.yaw j d _))
      rw [← map_sub, yaw_eq, yaw_eq, add_sub_add_right_eq_sub]
      exact (h.aim j).eff e.down⟩

theorem parade_vertical (j d) (e : P.scene.seed.edge v w) :
    (h.parade j).map (.vertical d e) = h.pinEdge j (d+1) e := by
  cases e <;> rfl

end Fits

namespace Spine

variable {P} (t : Spine P)

abbrev slot (v : P.scene.seed.Obj) (u : Line ℚ t.d) : Cell t := ⟨v,u⟩

abbrev Cell.By {t : Spine P} (c c' : Cell t) :=
  MX (Course.machine (x.machine m)) c.box c'.box

abbrev nav (v) {u u' : Line ℚ t.d} (f : u ⟶ u') : (t.slot v u).By (t.slot v u') :=
  t.cells.nav P.bill (P.quorum.obj v) f

abbrev stroke {v w} (e : P.scene.seed.edge v w) (u) : (t.slot v u).By (t.slot w u) :=
  t.cells.stroke P.bill (P.quorum.map e) u

def sweepMX {r s} (e : (yard.box P.scene.seed).edge r s) (u) :
    (t.slot r.2 u).By (t.slot s.2 u) :=
  match e with
  | .horizontal _ _ => MX.id _ _
  | .vertical _ f => t.stroke f u

lemma nav_at (j d v) {u u' : Line ℚ t.d} (f : u ⟶ u') :
    (t.cellsAt j).nav (P.row j) (P.pin j d v) f = (t.nav v f).retake (Sigma.mk j) := rfl

variable (h : P.Fits b n)

lemma stroke_at (j d) {v w} (e : P.scene.seed.edge v w) (u) :
    (t.cellsAt j).stroke (P.row j) (h.pinEdge j d e) u = (t.stroke e u).retake (Sigma.mk j) := by
  cases e <;> rfl

lemma sweep_at (j) {r s} (e : (yard.box P.scene.seed).edge r s) (u) :
    (t.cellsAt j).stroke (P.row j) ((h.parade j).map e) u = (t.sweepMX e u).retake (Sigma.mk j) := by
  cases e with
  | horizontal e v =>
    cases e
    change (((Shoot.id _ ((P.row j).grove.grain v.1)).mx.wl (P.row j).stamp.batch).wr
      ((t.wing j).sheet u).box) = _
    rw [Shoot.mx_id, MX.wl_id, MX.wr_id]
    rfl
  | vertical d e =>
    rw [h.parade_vertical]
    exact t.stroke_at h j (d+1) e u

variable {t h} {c c' : Cell t}

/-- Common warrant at the staggered fees. -/
structure Toll (c c' : Cell t) (d d') (f : c.By c') : Prop where
  src : c.On
  dst : c'.On
  pays : ∀ᶠ j in P.J.f,
    ((P.desk j).lease P.port).pass false (c.atRow d j) (c'.atRow d' j) (f.retake (Sigma.mk j))

/-- Common warrant throughout. -/
structure Tollbook (c c' : Cell t) (f : c.By c') : Prop where
  row (d) : Toll c c' d d f
  pays : (P.lamp.lease P.warp.st).pass false c.sheet c'.sheet f

namespace Pilot

variable (H : t.Pilot h)
include H

lemma nav {v u u'} (f : u ⟶ u') (k : (t.slot v u).On) (l : (t.slot v u').On) :
    Tollbook _ _ (t.nav v f) where
  pays := H.flat.leased.nav (P.quorum.obj v) f k.1 l.1
  row d := ⟨k,l,by
    filter_upwards [H.row,k.late h d,l.late h d] with j r e g
    exact r.leased.nav (P.pin j d v) f e g⟩

lemma stroke {v w u} (f : P.scene.seed.edge v w)
    (k : (t.slot v u).On) (l : (t.slot w u).On) :
    Tollbook _ _ (t.stroke f u) where
  pays := H.flat.leased.stroke (P.quorum.map f) u k.1 l.1
  row d := ⟨k,l,by
    filter_upwards [H.row,k.late h d,l.late h d] with j r e g
    rw [← t.stroke_at h j d]
    exact r.leased.stroke (h.pinEdge j d f) u e g⟩

lemma sweep {r s u} (e : (yard.box P.scene.seed).edge r s)
    (k : (t.slot r.2 u).On) (l : (t.slot s.2 u).On) :
    Toll _ _ (r.1+1) (s.1+1) (t.sweepMX e u) := by
  refine ⟨k,l,?_⟩
  filter_upwards [H.row,k.late h (r.1+1),l.late h (s.1+1)] with j q g a
  rw [← t.sweep_at h j]
  exact q.leased.stroke ((h.parade j).map e) u g a

lemma step (k : c.On) (d) : Toll c c (d+1) (d+2) (MX.id _ _) :=
  H.sweep (.horizontal (G := yard) (.step d) c.v) (u := c.u) k k

end Pilot
end Spine

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
