module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BidiskMarks

/-!
# HodgeEstimate seats, evaluated nodes and stage marks

*Arithmetic estimates* H and §11.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open MarkedSystems Puiseux VolumeComparison Puiseux CompositeHeights
variable [Digit] {V : Chapel} {I : Type} {i : I}

namespace Tent
variable {t : Tent V}

lemma sub (t : Tent V) : t.rs ≤ t.m.size := t.rs_le.trans t.fit.sub

/-- A sector and sheet-motion parameter. -/
abbrev Seat (t : Tent V) := ↥(pod t.rs t.rw)

namespace Seat
variable (u : t.Seat)
abbrev s := u.val.1
abbrev z := u.val.2
def root (e : ℕ+) := q (u.z / e.val)

lemma eq (e : ℕ+) : u.root e ^ e.val = q u.z := q_div_pow ..

lemma audible (e : ℕ+) : t.Audible e u.s (u.root e) :=
  ⟨u.2.1, q_ne _, by rw [← norm_pow, u.eq]; exact u.2.2⟩

lemma ms : ‖u.s‖ < t.m.size := u.2.1.trans_le t.sub
lemma gs : ‖u.s‖ < t.g.r := u.2.1.trans_le t.rs_le
lemma mw : ‖q u.z‖ < t.m.r := u.2.2.trans_le t.rw_le

def still : t.Seat := ⟨(0,u.z),pod_zero u.2⟩

end Seat
end Tent

variable {a : Hour V I} {b : TestBlocks V} {t : Tent V} {p : a.Choice i}

namespace TestBlocks

abbrev Y (b : TestBlocks V) := ∀ j, (b.f j).P.Y

/-- A system of markings over nodes. No constraints across duplicate non-start
nodes; no requirement of continuity along a stem. -/
structure Cast (b : TestBlocks V) (p : a.Choice i) (u : t.Seat) where
  y : b.Y
  at_start (j : b.B) : a.At p (b.key j) u.s (q u.z) (y j)
  node (j : b.B) (k : b.rank j) (x : t.g.Node (b.key j) k) : (b.f j).P.Y
  at_node (j k x) : (b.f j).P.co (node j k x) =
    (a.place p u.s, a.node p t.g u.s (q u.z) (b.key j) k x)
  zero (j k) : node j k 0 = y j

def Cast.note {u : t.Seat} (c : b.Cast p u) (j : b.B) (k : b.rank j) :=
  (b.f j).brass.gen.note ((t.g.L.chord (b.key j)).name k) (c.node j k (Fin.last _))

end TestBlocks

namespace WindingLayout
variable {e : ℕ+} {L : WindingLayout b a}

def betti (L : WindingLayout b a) {u : t.Seat} (c : b.Cast p u) : L.Score t.g ℂ where
  σ := p.σ
  point j k x := (a.stop p).fr (b.key j) _ (c.node j k x)
  col j k i := c.note j k i

/-- Safety on the audible domain, uniformly in branches. -/
structure Hears (t : Tent V) (L : WindingLayout b a) (p : a.Choice i) (e : ℕ+) : Prop where
  safe {j x} (n : L.InitialConstraint e j x) (hx : t.g.Has (b.key j) x)
    {s w} (h : t.Audible e s w) : n.Safe p.σ s w
  cont {j x} (n : L.InitialConstraint e j x) (hx : t.g.Has (b.key j) x)
    {s w} (h : t.Audible e s w) (f) :
    ContinuousAt (fun z : ℂ × ℂ => eval p.σ (fuse z.1 z.2) (n.π f)) (s,w)

namespace Hears
variable (D : L.Hears t p e) (r : L.Rig t.g e)

def performance {s w} (h : t.Audible e s w) : L.Score t.g ℂ where
  σ := p.σ
  point j k n := (D.safe (r.startsAt j _ (t.g.has_node _ k n)) (t.g.has_node _ k n) h).hear
  col := r.col

end Hears
end WindingLayout

/-- Collection of basic stage assumptions. -/
structure House (t : Tent V) (a : Hour V I) : Prop where
  ha : a.Anchored t.m t.g.O
  isClassic : t.normalize = false → V.sheet = none

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
