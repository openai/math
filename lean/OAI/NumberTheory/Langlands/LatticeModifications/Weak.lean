module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-!
# Split reserve without alignment

For the activation side (doesn't need the payout price theorem).
Same proof as `Peak.Saddle.live`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Supply Wall PIT Lab Filter Topology

variable {R : Roster} {S : Shape R} {F G J : Face}

namespace Saddle

variable {m : Mount S F} {X : Counter S G} {Y : Counter S J}

structure Weak (s : Saddle m X Y) (hx : G → ℚ) (hy : J → ℚ) (C : ℚ) : Prop where
  left : m.IsRamp s.left
  right : m.IsRamp s.right
  nn_x : ∀ i, 0 ≤ hx i
  nn_y : ∀ i, 0 ≤ hy i
  pos : 0 < C
  cover : ∀ i ∈ F, i ∈ G ∨ i ∈ J
  overhead : m.overhead ≤ C • (G.extendTo F hx + J.extendTo F hy)

variable {s : Saddle m X Y} {hx : G → ℚ} {hy : J → ℚ} {C : ℚ}

lemma Good.weak (g : s.Good hx hy C) : s.Weak hx hy C where
  left := g.left
  right := g.right
  nn_x i := (g.pos_x i).le
  nn_y i := (g.pos_y i).le
  pos := g.pos
  cover := g.cover
  overhead := le_of_eq g.overhead

variable {T : Type} {U : UFrame T}

namespace Weak

variable (g : s.Weak hx hy C)
include g

lemma flip : s.flip.Weak hy hx C where
  left := g.right
  right := g.left
  nn_x := g.nn_y
  nn_y := g.nn_x
  pos := g.pos
  cover i hi := (g.cover i hi).symm
  overhead := by rw [add_comm]; exact g.overhead

lemma mount : m.Good := g.left.mount

lemma unit_nonneg (i : F) : 0 ≤ G.extend hx i + J.extend hy i :=
  add_nonneg (Face.extend_nonneg g.nn_x _) (Face.extend_nonneg g.nn_y _)

lemma unit_pos (i : F) (h : 0 < m.overhead i) : 0 < G.extend hx i + J.extend hy i :=
  pos_of_mul_pos_right (h.trans_le (g.overhead i)) g.pos.le

/-- Peak aperture overhead only needs the reserve payment r to exceed C
times the (positive) limiting aperture. -/
lemma live {a : Sway U} {r : ℚ}
    (ha : 0 < Sway.limitHom _ a) (hr : Sway.limitHom _ a * C < r)
    {x y d e}
    (px : X.ledger.live (x - r • G.extend hx) d)
    (py : Y.ledger.live (y - r • J.extend hy) e) :
    (m.head U).live (x + y)
      (m.climb a + m.convert s.left U d + m.convert s.right U e) := by
  rw [show x+y = r • (G.extend hx + J.extend hy)
    + (x - r • G.extend hx) + (y - r • J.extend hy) by rw [smul_add]; abel]
  refine g.right.live_add _ (g.left.live_add _ (g.mount.live_climb_sparse ?_ ha ?_ ?_) px) py
  · intro i hi
    rw [Pi.smul_apply, Pi.add_apply,
      G.supports_extend hx i (fun h => hi (g.left.sub h)),
      J.supports_extend hy i (fun h => hi (g.right.sub h)), add_zero, smul_zero]
  · intro i
    apply le_trans (mul_le_mul_of_nonneg_left (g.overhead i) ha.le)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr.le (g.unit_nonneg i)
  · intro i hi
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (g.overhead i) ha.le)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hr (g.unit_pos i hi)

lemma reserve {a : Sway U} {b : ℚ}
    (ha : 0 < Sway.limitHom _ a) (h : Sway.limitHom _ a ≤ b) :
    Sway.limitHom _ a * C < (C + 1) * b := by
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_right (lt_add_one _) ha).trans_le
    (mul_le_mul_of_nonneg_left h (add_nonneg g.pos.le zero_le_one))

end Weak
end Saddle

namespace Duo

variable {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
variable (p : Duo x y v)

structure Loose : Prop where
  saddle : p.saddle.Weak x.H y.H p.C
  left : WharfLe x.wharf v.wharf
  right : WharfLe y.wharf v.wharf

variable {p}

lemma Fits.loose (h : p.Fits) : p.Loose :=
  ⟨h.saddle.weak,h.left,h.right⟩

lemma Loose.flip (h : p.Loose) : p.flip.Loose :=
  ⟨h.saddle.flip,h.right,h.left⟩

end Duo
end OAI.NumberTheory.Langlands.LatticeModifications.Peak

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}

namespace Bracket

variable {p : Duo x y v} {h : ℚ} {a : Bracket x y}

lemma Open.wlive (fits : p.Loose) (g : Open p h a) (j : Window h) :
    v.head.Live (tag p a j) := by
  unfold PIT.Heading.Live
  rw [width_tag]
  refine fits.saddle.live (a := Sway.const v.U j) ?_ (fits.saddle.reserve ?_ ?_) g.left g.right
  · simpa using j.prop.1
  · simpa using j.prop.1
  · simpa using j.prop.2

theorem Open.wvaluable (fits : p.Loose)
    (g : Open p h a) (j : Window h) :
    Valuable (v.turret.station v.wharf.st) v.head (upper p a j) where
  swarm := by unfold upper; dsimp only; rw [width_tag]; exact swarm_up g.closed _ rfl
  live := g.wlive fits _

end Bracket
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
