module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.FormalArc
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Noncollision

/-!
# LiftConstruction up an arithmetic score

*Arithmetic estimates* H and §11. One lift for each vertex; in particular a common lift for
the start points on a given block, likewise the end points.

H uses the static sheet, K can move. In either case use true=s,
false=root of w (H: root of t). Common series denominator e.
Not putting any convergence or height hypotheses here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix CompositeHeights VolumeComparison Puiseux

variable [Digit] {V : Chapel} {I : Type}

def RouteSelection.Has (g : RouteSelection V) (j : V.J) (x : Option V.A) : Prop :=
  ∀ z, x = some z → z ∈ g.vertices j

lemma RouteSelection.has_start (g : RouteSelection V) (j : V.J) : g.Has j none := fun _ h => nomatch h

lemma RouteSelection.has_node (g : RouteSelection V) (j : V.J) (i n) : g.Has j (g.node j i n) :=
  fun z h => (g.mem_vertices j z).2 ⟨i, n, h⟩

def Hour.path (a : Hour V I) (j : V.J) (x : Option V.A) : Polynomial qbar :=
  x.elim (a.u j) (fun _ => 0)

namespace WindingLayout
variable {b : TestBlocks V} {a : Hour V I} (L : WindingLayout b a)

abbrev InitialConstraint (e : ℕ+) (j : b.B) (x : Option V.A) :=
  Reed V.sheet (b.f j).C (x.getD 0) a.b (L.F j) (a.path (b.key j) x) e

/-- Includes both columns and their frame denominator. -/
structure Rig (g : RouteSelection V) (e : ℕ+) where
  startsAt (j : b.B) (x : Option V.A) (h : g.Has (b.key j) x) : L.InitialConstraint e j x
  col (j : b.B) (i : b.rank j) : b.rank j → DigitRing L.K.len

namespace Rig
variable {L} {g : RouteSelection V} {e : ℕ+} (r : L.Rig g e)

def start (j : b.B) : L.InitialConstraint e j none :=
  r.startsAt j none (g.has_start _)

def score : L.Score g (Puiseux Bool qbar) where
  σ := HahnSeries.C
  point j i n := (r.startsAt j _ (g.has_node _ i n)).π
  col := r.col

open MarkedSystems Puiseux

end Rig

open MarkedSystems Puiseux

/-- Reduction map at bar and desired width. -/
abbrev drop (j : b.B) := (b.f j).tower.lower L.le_bar

/-- Start-point startsAt reduces to grip coordinates at the sector. -/
def Align {e : ℕ+} {i : I} (p : a.Choice i) (z : ℂ) {j : b.B}
    (r : L.InitialConstraint e j none) : Prop :=
  ∀ h : r.Safe p.σ 0 (q (z / e.val)), (L.grip j).Arrives p z (h.hear.comp (L.drop j).ψ)

/-- Over auxiliary, columns read from arithmetic vectors at reduced startsAt.
The frame there over qbar is simply the reduced nail's coefficient at zero. -/
def Written (g : RouteSelection V) {e : ℕ+} (j : b.B)
    (r : L.InitialConstraint e j (some (b.f j).C.aux))
    (col : b.rank j → b.rank j → DigitRing L.K.len) : Prop :=
  ∃ (p : (b.f j).levels L.K.len →+* qbar),
    (b.f j).Lies p a.b (a.b (b.f j).C.aux) ∧
    (∀ t, (r.π ((L.drop j).ψ t)).coeff 0 = p t) ∧
      ∃ v, a.Sounds (b.key j) v ∧ ∀ i, col i = v L.K.len p ((g.L.chord (b.key j)).name i)

namespace Rig
variable {L} {g : RouteSelection V} {e : ℕ+} (r : L.Rig g e)

def Writes : Prop :=
  ∀ j h, L.Written g j (r.startsAt j _ h) (r.col j)

def Aligned {i : I} (p : a.Choice i) (z : ℂ) : Prop :=
  ∀ j, L.Align p z (r.start j)

end Rig
end WindingLayout

/-- Parameters determined once for all, before scale.
Short at g.c = c, root annulus through c'. -/
structure Tent (V : Chapel) where
  m : Stage V
  g : RouteSelection V
  c : ℝ
  c' : ℝ
  /-- Radius (open disk) for series and Puiseux evaluations. -/
  rw : ℝ
  /-- s movement (open disk). -/
  rs : ℝ
  fit : g.Fits m
  c_pos : 0 < c
  c_lt : c < c'
  c'_one : c' < 1
  gc : g.c = c
  c'_rw : c' < rw
  rw_le : rw ≤ m.r
  rs_pos : 0 < rs
  rs_le : rs ≤ g.r
  C : ℕ
  normalize : Bool

namespace WindingLayout

variable {b : TestBlocks V} {a : Hour V I}

/-- Arithmetic gate inputs. -/
structure LoopData (L : WindingLayout b a) (t : Tent V) (e : ℕ+) where
  kits : L.Kits
  rig : L.Rig t.g e

variable {L : WindingLayout b a} {t : Tent V} {e : ℕ+}
  (m : L.LoopData t e)

def LoopData.u {ι : Type} (l : ι → ℕ) (v : ι) (d : ℕ) :
    GL (L.label l v d) (Puiseux Bool qbar) :=
  m.rig.score.play m.kits t.normalize t.C l v d

/-- Validity for all tuned-in choices. `Align` and `Written` here will be
used on nails with guaranteed safety there. -/
structure LoopData.Valid : Prop where
  ready : L.Ready m.kits t.normalize
  writes : m.rig.Writes
  aligned {i : I} (p : a.Choice i) (h : a.TunedIn p t.g) (z : ℂ)
      (hz : ‖MarkedSystems.Puiseux.q z‖ < t.rw) : m.rig.Aligned p z

end WindingLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
