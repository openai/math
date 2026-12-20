/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Polar
public import OAI.NumberTheory.RankCircuits.SQ.Route.Arc

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

open IPred

theorem pack {G : Scale} [G.Pocket] {J : NSA.Obj.{0}} [G.Small J]
    (L R : J → ℝˢ)
    (span : ∀ j, L j < R j) (apart : Pairwise fun i j => R i ≤ L j ∨ R j ≤ L i)
    (f : ℝˢ → G.R) (m : Monotone f)
    (l r : G.R) (le : l ≤ r)
    (lo : ∀ j, l ≤ f (L j)) (hi : ∀ j, f (R j) ≤ r)
    (lL : Legal L := by legal) (lR : Legal R := by legal) (lf : Legal f := by legal) :
    Scale.sum (fun j => f (R j) - f (L j)) ≤ r - l := by
  rcases isEmpty_or_nonempty J with h|h
  · refine le_trans (b := 0) ?_ (sub_nonneg.mpr le)
    focus_sum
    intro j
    exact isEmptyElim j
  let p j : IPred J := ppred fun i => R i ≤ L j
  have mem i j : i ∈ p j ↔ R i ≤ L j := mem_ppred (by legal) i
  have : Testable (IPred J) := G.pocket_fun J (fixed Prop) (by
    rw [show hlog (hcard (fixed Prop)) = std (Real.log (Nat.card Prop)) by standardize; rfl]
    trop)
  let g (u : IPred J) (i : J) := if i ∈ u then f (R i) else l
  obtain ⟨a,la,top⟩ := (show Legal g by legal).choose_max (by legal)
  let v u := g u (a u)
  calc
    _ ≤ Scale.sum (fun j => v (plus j (p j)) - v (p j)) := by
      focus_sum
      intro j
      apply sub_le_sub
      · simpa [v,g] using top (plus j (p j)) j
      · unfold v g
        split
        · exact m ((mem ..).mp ‹_›)
        · exact lo j
    _ = v fullP - v emptyP :=
      sum_chain p
        (by simp only [mem,not_le]; exact span)
        (by simp only [mem]; exact fun _ j _ a b => a.trans ((span j).le.trans b))
        (by simp only [mem]; exact fun _ _ a b => by_contra fun n => (apart n).elim a b)
        v
    _ ≤ _ := by simp [v,g,hi]

/-- Cold error capture prefix (after hot image),
for pricing against a template. -/
def stash (z : Station) (s : Slot) (p : HPrime)
    (depth : z.G.R) (u v : (z.X s).Sub) :=
  piece z s p (paint z s p v ⊔ (JointObj z s p).rollIm depth) u

@[legal] theorem legal_stash (z : Station) : Legal (stash z) := by unfold stash; legal

variable {s : Slot} {p : HPrime}

theorem Socket.stash {X} (a : k.Socket p s X)
    {u} (sp : (z.rad s).Split k.g u) (v) :
    (a.view u).leak (a.view v) ≤ₐ[k.g.v]
      (stash z s p a.depth u v a.r - stash z s p a.depth u v a.l).val := by
  unfold Setup.stash
  have zero : a.tap.image ((JointObj z s p).rollIm a.depth) ≤ ⊥ :=
    Hom.image_le.mpr a.roll
  have t := a.take sp (paint z s p v ⊔ (JointObj z s p).rollIm a.depth)
  rwa [Hom.image_sup,le_bot_iff.mp zero,sup_bot_eq,← a.read] at t

namespace Sweep

variable {J : NSA.Obj.{0}}

/-- Bundle of sockets on a slot at a single lit prime. -/
structure Carriage (q : Sweep k I) (i : I) (p : HPrime) (X : J → z.H.Obj) where
  left : ℝˢ
  right : ℝˢ
  order : left ≤ right
  lit : k.Lit p
  state (a : J) : k.Socket p (q.s i) (X a)
  fits (a) : left ≤ (state a).l ∧ (state a).r ≤ right
  span (a) : (state a).l < (state a).r
  apart : Pairwise fun a b => (state a).r ≤ (state b).l ∨ (state b).r ≤ (state a).l
  depth : z.G.R
  nonneg : 0 ≤ depth
  matches_depth (a) : (state a).depth = depth
  view_ok : Legal (fun a => (state a).view)
  l_ok : Legal (fun a => (state a).l)
  r_ok : Legal (fun a => (state a).r)

variable {q : Sweep k I} {i j : I} {X : J → z.H.Obj}

namespace Carriage
variable (c : q.Carriage i p X)

abbrev lower (a) := (c.state a).l
abbrev upper (a) := (c.state a).r
abbrev see (a) := (c.state a).view

@[legal] theorem legal_lower : Legal c.lower := c.l_ok
@[legal] theorem legal_upper : Legal c.upper := c.r_ok
@[legal] theorem legal_see : Legal c.see := c.view_ok

variable [z.G.Small J] [k.g.Small J] [Soundness]
variable (lx : Legal X)
include lx

theorem dim {u} (paid : k.Paid (q.s i) u) (v) :
    (Scale.sum (fun a => (c.see a u).leak (c.see a v))) ≤ₐ[k.g.v]
      (c.depth * u.leak v).val := by
  have sp : (z.rad (q.s i)).Split k.g u :=
    (Paid.stable (q.good_f i) paid).split.weaken (by xtrop)
  let f := stash z (q.s i) p c.depth u v
  have per :
      (Scale.sum (fun a => (c.see a u).leak (c.see a v))) ≤ₐ[k.g.v]
      Scale.sum (fun a => f (c.upper a) - f (c.lower a)) := by
    vfocus_sum
    intro a
    unfold f
    rw [← c.matches_depth a]
    exact (c.state a).stash sp v
  have live : z.Live (q.s i) := by xtrop only [q.good i]
  have total := pack c.lower c.upper c.span c.apart f
    (c.lit.piece_mono live _ _) 0 (c.depth * u.leak v)
    (mul_nonneg c.nonneg (Sub.leak_nonneg ..))
    (fun _ => (c.lit.piece_bounds live _ _ _).1)
    (fun _ => (c.lit.piece_bounds live _ _ _).2.trans
      ((c.lit.model live).leak_sup le_rfl c.nonneg u v))
  exact per.trans (by xrtrop only [total])

theorem cost {U V} (pu : k.PaidFlag (q.s i) U)
    (bu : U.box q.A) (bv : V.box q.A) :
    (Scale.sum (fun a => ((c.see a).map U).over ((c.see a).map V))) ≤ₐ[k.g.v]
      (c.depth * U.over V).val := by
  have eq a := q.field.over (bu.map (c.see a)) (bv.map (c.see a))
  simp_rw [← eq,← q.field.over bu bv]
  have := q.mass
  vfocus_sum +swap [q.field.area]
  exact fun t => c.dim lx (pu.cut t) _

end Carriage

namespace Run
variable [Soundness] (u : q.Run) (d : I → q.game.D)
variable (A : q.Template i) (B : q.Template j)
variable (c : q.Carriage i p X) (e : q.Carriage j p X)

def take := u.pot i p c.right - u.pot i p c.left

def loss :=
  A.base.over (u.reply i (d i)) + (u.floor i).over A.foot

variable [z.G.Small J]

def cargo (r) :=
  Scale.sum (fun a => (X a).dim * priceTag r
    ((c.see a).map A.base) ((e.see a).map B.base)
    ((c.see a).map A.foot) ((e.see a).map B.foot))

variable [k.g.Small J] [Tight] (lx : Legal X)
include lx
variable (pd : u.Paid) (apart : q.group i ≠ q.group j)
variable (sync : ∀ a, (c.state a).feed = (e.state a).feed)

include pd

omit [Tight] in
private theorem error_sum :
    Scale.sum (fun a => u.starError d A (c.see a)) ≤ₐ[k.g.v]
      (c.depth * u.loss d A).val := by
  unfold starError loss
  tally_xrtrop only [c.cost lx A.paid A.box_base (u.reply_box i (d i)),
    c.cost lx (u.floor_paid pd i) (u.floor_box i) A.box_foot]

include apart sync

private theorem signal_sum :
    (q.α j * Scale.sum (fun a => u.signal d (c.see a) (e.see a))).val ≤ₐ[k.g.v] u.take c := by
  have m := u.pot_mono c.lit i
  have total := pack c.lower c.upper c.span c.apart (u.pot i p) m _ _
    (m c.order) (fun a => m (c.fits a).1) (fun a => m (c.fits a).2)
  have per :
      (q.α j * Scale.sum (fun a => u.signal d (c.see a) (e.see a))).val ≤ₐ[k.g.v]
      Scale.sum (fun a => u.pot i p (c.upper a) - u.pot i p (c.lower a)) := by
    vfocus_sum
    exact fun a => u.signal_pot d _ _ pd apart (sync a)
  exact per.trans (by unfold take; xrtrop only [total])

theorem ship {r} (hi : q.r i ≤ r) (hj : q.r j ≤ r) :
    (q.α i * q.α j * cargo A B c e r).val ≤ₐ[k.g.v]
    (q.α i * u.take c + q.α j * u.take e +
      q.α i * q.α j * (2 * (q.r i + q.r j)) *
        (c.depth * u.loss d A + e.depth * u.loss d B)).val := by
  let s₁ := Scale.sum fun a => u.signal d (c.see a) (e.see a)
  let s₂ := Scale.sum fun a => u.signal d (e.see a) (c.see a)
  let x₁ := Scale.sum fun a => u.starError d A (c.see a)
  let x₂ := Scale.sum fun a => u.starError d B (e.see a)
  have h : cargo A B c e r ≤ s₁ + s₂ + 2 * (q.r i + q.r j) * (x₁ + x₂) := by
    unfold cargo s₁ s₂ x₁ x₂ starError
    focus_sum
    exact fun _ => u.tag_le d _ _ _ _ hi hj
  unfold s₁ s₂ x₁ x₂ at h
  xrtrop only [h,q.α_ok i,q.α_ok j,q.r_ok i,q.r_ok j,
    u.signal_sum d c e lx pd apart sync,
    u.signal_sum d e c lx pd apart.symm (fun a => (sync a).symm),
    u.error_sum d A c lx pd,u.error_sum d B e lx pd]

end Run

end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
