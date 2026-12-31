module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Shape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Pulse
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Projects
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic

/-!
# Stage

A valid pulse on a full arithmetic with valid places, with constants chosen.
The common setup for the pose construction. Later we'll specialize to the base.

Notation:
* `d.c`: pulse, `d.v`: validity, `d.g`: shape constants; `d.P`: places.
* `d.T n`: slot tape on neutral bundle `d.base n` of width `n + 1`.
* `d.Q h`: width projection when `h : n ≤ m`.
* Main tape index: `d.w`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac

/-- Common setup for pose construction. -/
structure Stage where
  R : Arith
  [full : R.Full]
  P : PrimePlaces R
  pv : P.Valid
  M : Type
  [measurable : MeasurableSpace M]
  [metric : MetricSpace M]
  [compact : CompactSpace M]
  [borel : BorelSpace M]
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [fd : FiniteDimensional ℂ V]
  L : ℝ
  c : Pulse P M V L
  v : c.Valid
  g : Shape L

namespace Stage

attribute [instance] full measurable metric compact borel normed inner fd

variable (d : Stage)

abbrev U := d.c.U
abbrev σ := d.c.σ
abbrev q := d.c.q
abbrev K := d.c.K
abbrev w := d.g.w
abbrev T := d.c.τ
abbrev base (n) := (d.T n).base

theorem pvU : d.P.ValidOn d.U := d.pv.mono (subset_univ _)

instance good (p) : (d.P.spec p).Good := d.pv.spec (mem_univ _)

theorem weight (p) : (d.P.place p).weight = 1 := d.pv.weight (mem_univ _)

theorem probe : d.q.Valid := d.v.probe

theorem valid (n) : (d.T n).Valid d.P d.U d.σ := d.v.valid n

theorem neutral (n) : (d.base n).Neutral := (d.valid n).neutral

instance prob : IsProbabilityMeasure d.c.σ := (d.valid 0).prob

theorem size (n) : (d.T n).width = n + 1 := d.v.width n

theorem mult (n) : (d.T n).mult = 1 := d.v.mult n

theorem rank (n) : (d.base n).rank = n + 1 := by
  rw [(d.valid n).rank, d.mult, d.size, one_mul]

theorem rank_pos (n) : 0 < (d.base n).rank := by rw [d.rank]; positivity

variable {n m : ℕ} {B C : Box d.L} {s : Set d.M}

theorem rk_slot (h : B.mass ≤ (d.T n).width) : rk ((d.T n).slot B) = B.mass := by
  rw [(d.valid n).rk_slot h, d.mult, one_mul]

theorem rk_cell (h : B.mass < (d.T n).width) (hs : MeasurableSet s) :
    rk (((d.T n).mark B).cell s) = B.mass * d.σ.real s := by
  rw [(d.valid n).rk_cell h hs, d.mult, one_mul]

theorem wider (h : n ≤ m) : (d.T n).width ≤ (d.T m).width := by
  simpa [d.size]

theorem fit (h : d.g.Near B C) : B.mass < (d.T d.w).width := (d.size _).symm ▸ h.fit

theorem Dfit (t : ℝ) : (d.g.D.shift t).mass < (d.T d.w).width := by
  rw [d.size]
  exact d.g.d_fit t

theorem Efit (t : ℝ) : (d.g.E.shift t).mass < (d.T d.w).width := by
  rw [d.size]
  exact d.g.e_fit t

theorem Wfit (t : ℝ) : (d.g.W.shift t).mass < (d.T d.w).width :=
  d.fit (d.g.near_refl t)

theorem Sfit (t : ℝ) : (d.g.S.shift t).mass < (d.T d.w).width :=
  d.fit (d.g.close (s := t) (t := t) (by simpa using d.g.pos.le)).near

theorem Sfull (t : ℝ) : (d.g.S.shift t).mass = (d.T 0).width := by
  rw [mass_shift, d.g.mass,d.size]
  simp

/-- Chosen width projection. -/
def Q (h : n ≤ m) : Mor (d.base m).gen (d.base n).gen := d.v.proj h

theorem projects (h : n ≤ m) : (d.T m).Projects (d.T n) (d.Q h) := d.v.projects_proj h

theorem integral (h : n ≤ m) : (d.base m).Integral (d.base n) (d.Q h) :=
  (d.projects h).integral

theorem push (h : n ≤ m) (fit : B.mass ≤ (d.T n).width) :
    (d.Q h).push ((d.T m).slot B) = (d.T n).slot B := (d.projects h).push fit

theorem monicOn (h : n ≤ m) (fit : B.mass ≤ (d.T n).width) :
    (d.Q h).MonicOn ((d.T m).slot B) := d.v.monicOn_proj h fit

end Stage
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
