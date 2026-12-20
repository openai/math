/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Carriage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

structure Canal (q : Sweep k I) (i j : I) where
  p : HPrime
  n : ℕˢ
  lit : k.Lit p
  J : NSA.Obj.{0}
  small : k.g.Small J
  s : J → Slot
  t : J → Slot
  ls : Legal s
  lt : Legal t
  low (a) : (s a).RadSub (q.s i)
  high (a) : (t a).RadSub (q.s j)
  pair (a) : z.Pairing (s a) (t a) p n
  apart : Pairwise fun a b => (s a).Apart (s b)

namespace Canal
variable {i j : I} (c : q.Canal i j)

def ratio := c.p.num ^ c.n
theorem pos : 0 < c.ratio := lt_of_lt_of_le zero_lt_one (one_le_num_pow ..)

def depth := arcDepth z c.p (q.s i) (q.s j)

theorem bounds : 0 ≤ c.depth ∧ k.g.Mod c.depth :=
  arcDepth_bounds c.lit (q.good i) (q.good j)

theorem entry (a) : k.Arc c.p c.n (q.s i) (q.s j) (c.s a) (c.t a) :=
  ⟨c.pair a,c.lit,c.low a,c.high a,q.good i,q.good j⟩

theorem before {a b} (h : (c.s a).b ≤ (c.s b).a) :
    (c.t a).b ≤ (c.t b).a := by
  rw [(c.pair a).right,(c.pair b).left]
  exact mul_le_mul_of_nonneg_left h c.pos.le

attribute [legal] ls lt
attribute [instance] small
instance : z.G.Small c.J := c.small.mono (by xtrop)

abbrev node (a) := z.Lens (c.s a) (c.t a) c.p

@[legal] theorem legal_node : Legal c.node := by unfold node; legal

def left : q.Carriage i c.p c.node where
  left := (q.s j).a / c.ratio
  right := (q.s j).b / c.ratio
  order := by xtrop only [c.pos]
  lit := c.lit
  state a := (c.entry a).low
  fits a := by
    have h := HB.subset.mp (((c.t a).le_def _).mp (c.high a).le).1
    change (q.s j).a ≤ (c.t a).a ∧ (c.t a).b ≤ (q.s j).b at h
    rw [(c.pair a).left,(c.pair a).right] at h
    exact ⟨(div_le_iff₀' c.pos).mpr h.1,(le_div_iff₀' c.pos).mpr h.2⟩
  span a := (c.s a).lt
  apart := c.apart
  depth := c.depth
  nonneg := c.bounds.1
  matches_depth _ := rfl
  view_ok := by unfold Arc.low; simp only; legal
  l_ok := by change Legal (fun a => (c.s a).a); legal
  r_ok := by change Legal (fun a => (c.s a).b); legal

def right : q.Carriage j c.p c.node where
  left := c.ratio * (q.s i).a
  right := c.ratio * (q.s i).b
  order := by xtrop only [c.pos]
  lit := c.lit
  state a := (c.entry a).high
  fits a := by
    change _ ≤ (c.t a).a ∧ (c.t a).b ≤ _
    rw [(c.pair a).left,(c.pair a).right]
    have h := HB.subset.mp (((c.s a).le_def _).mp (c.low a).le).1
    exact ⟨mul_le_mul_of_nonneg_left h.1 c.pos.le,mul_le_mul_of_nonneg_left h.2 c.pos.le⟩
  span a := (c.t a).lt
  apart := fun _ _ ne => (c.apart ne).imp (fun h => c.before h) (fun h => c.before h)
  depth := c.depth
  nonneg := c.bounds.1
  matches_depth _ := rfl
  view_ok := by unfold Arc.high; simp only; legal
  l_ok := by change Legal (fun a => (c.t a).a); legal
  r_ok := by change Legal (fun a => (c.t a).b); legal

theorem sync (a) : (c.left.state a).feed = (c.right.state a).feed :=
  (c.entry a).sync

variable [Soundness] (u : q.Run) (d : I → q.game.D)
variable (A : q.Template i) (B : q.Template j)

def value (r) :=
  q.α i * q.α j * Run.cargo A B c.left c.right r

def rent :=
  q.α i * q.α j * (2 * (q.r i + q.r j)) *
    (c.depth * u.loss d A + c.depth * u.loss d B)

theorem ship [Tight] (pd : u.Paid) (ne : q.group i ≠ q.group j)
    {r} (hi : q.r i ≤ r) (hj : q.r j ≤ r) :
    c.value A B r ≤ₐ[k.g.v]
      (q.α i * u.take c.left + q.α j * u.take c.right + c.rent u d A B).val :=
  u.ship d A B c.left c.right (by legal) pd ne c.sync hi hj

end Canal

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
