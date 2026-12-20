/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Gain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}


/-- Partition into high and low cards; high-low links; lows share a group. -/
structure Ridge (q : Sweep k I) (H L : Type) where
  cover : (H ⊕ L) ≃ I
  link (a b) : q.Link (cover (.inl a)) (cover (.inr b))
  co (b c) : q.group (cover (.inr b)) = q.group (cover (.inr c))

namespace Ridge

variable {H L : Type} (r : q.Ridge H L)

def hi (a) := r.cover (.inl a)
def lo (b) := r.cover (.inr b)

theorem hi_inj : Function.Injective r.hi := fun _ _ e => Sum.inl.inj (r.cover.injective e)
theorem lo_inj : Function.Injective r.lo := fun _ _ e => Sum.inr.inj (r.cover.injective e)

variable [Fintype H] [Fintype L]

theorem split {M : Type*} [AddCommMonoid M] (f : I → M) :
    ∑ i, f i = (∑ a, f (r.hi a)) + ∑ b, f (r.lo b) := by
  rw [← Equiv.sum_comp r.cover f,Fintype.sum_sum_type]
  rfl

variable [Soundness]

variable (u : q.Run) (d : I → q.game.D) (P : H → L → z.G.R)

/-- trace to pay HH. -/
def north :=
  ∑ a, ∑ c, q.joint (r.hi a) (r.hi c) * u.pair d (r.hi a) (r.hi c)

/-- trace to pay from lows. -/
def south :=
  ∑ b, ∑ i, q.joint (r.lo b) i * u.pair d (r.lo b) i

/-- Weighted prize. -/
def win := ∑ a, ∑ b, q.joint (r.hi a) (r.lo b) * P a b

/-- Total shortage. -/
def loss := ∑ a, ∑ b, u.shortage d (r.hi a) (r.lo b) (P a b)

private def bridge :=
  ∑ a, ∑ b, q.joint (r.hi a) (r.lo b) * u.pair d (r.hi a) (r.lo b)

private theorem trace :
    u.trace d = r.north u d + r.bridge u d + r.south u d := by
  rw [Run.trace,r.split,north,bridge,← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => r.split _)

variable (stop : Finset HPrime)
  (good : ∀ p ∈ stop, p ∈ k.roof.pays ∧ p.num ≼ 1)

/-- Further reserve from highs. -/
def stash :=
  ∑ a, q.α (r.hi a) * ∑ p ∈ stop, u.fund (r.hi a) p

include good

private theorem cover_bridge :
    r.bridge u d + r.win P + r.stash u stop ≤
      (∑ i, q.α i * u.credit i) + r.loss u d P := by
  have pay : r.bridge u d + r.win P ≤
       (∑ a, q.α (r.hi a) * ∑ b, u.down (r.hi a) (r.lo b)) +
       (∑ a, ∑ b, q.α (r.lo b) * u.up (r.hi a) (r.lo b)) +
       r.loss u d P := by
    unfold bridge win loss
    focus_sum; intro a
    focus_sum; intro b
    unfold Run.shortage
    cash only
  rw [r.split]
  refine le_trans (add_le_add pay le_rfl) ?_
  rw [add_right_comm _ (r.loss ..),add_right_comm _ _ (r.stash ..)]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · unfold stash
    focus_sum
    intro a
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (u.down_sum_plus _ r.lo r.lo_inj r.co (r.link a) stop good)
      (by xrtrop only [q.α_ok (r.hi a)])
  · rw [Finset.sum_comm]
    focus_sum
    intro b
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (u.up_sum _ r.hi r.hi_inj) (by xrtrop only [q.α_ok (r.lo b)])

/-- Relay-adjusted Euler inequality.
Use high or low prize and bound losses by high or low gain. -/
theorem euler [Tight] (pd : u.Paid) (sel : u.Select d) :
    (q.κ * k.deficit u.Z + (∑ i, q.α i * u.expense i (d i)) +
      r.win P + r.stash u stop).val ≤ₐ[k.g.v]
    (q.slack + r.north u d + r.south u d + r.loss u d P).val := by
  have e := u.euler d pd sel
  simp only [mul_add,Finset.sum_add_distrib,r.trace u d] at e
  xrtrop +cash only [e, r.cover_bridge u d P stop good]
end Ridge

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
