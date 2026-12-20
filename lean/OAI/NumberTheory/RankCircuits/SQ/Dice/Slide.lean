/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Scene
public import OAI.NumberTheory.RankCircuits.SQ.Dice.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
variable [Soundness]

/-- Reward retained in an event. -/
def reward (g f : a.Profile) (H L : a.b.State) (Z) (i d) :=
  k.rebate (a.b.s i) (a.b.run (a.showAt g f i d (H i)) Z) (L i).1

/-- Degree plus tilt quote. -/
def color (c : z.G.R) (i : I) (X : (z.X (a.b.s i)).Sub) :=
  (k.body (a.b.s i) 0).d X + c * X.dim

/-- Receipt for tightening the scene from high to low endpoint. -/
def receipt (g f : a.Profile) (H L : a.b.State) (c Z) (i d) :=
  a.color c i (L i).1 -
    a.color c i ((a.preview g f Z i d ⊓ (H i).1) ⊔ (L i).1) +
    a.reward g f H L Z i d

@[legal] theorem legal_reward : Legal a.reward := by unfold reward; legal
omit [Soundness] in
@[legal] theorem legal_color : Legal a.color := by unfold color; legal
@[legal] theorem legal_receipt : Legal a.receipt := by unfold receipt; legal

theorem reward_nonneg (g f H L Z i d) : 0 ≤ a.reward g f H L Z i d := k.rebate_nonneg ..

section
variable {a} {H L : a.b.State} {Z : k.space.Sub} {C : ℝˢ}

theorem receipt_le (le : L ≤ H) (h : a.b.Tuned H) (l : a.b.Tuned L)
    (r : k.Regular C Z) (g f) (hg : a.Tune g) (hf : a.Tune f) (c i d) :
    a.receipt g f H L c Z i d ≤ₐ[k.T.v]
      (a.b.pot (a.showAt g f i d (L i)) c Z - a.b.pot (a.showAt g f i d (H i)) c Z).val := by
  have gain := (a.show_change g f (le i) d).value r
    ((a.scene_tuned g f hg hf i d).put (l i))
    ((a.scene_tuned g f hg hf i d).put (h i)) c
  rw [Bank.returnFee,Bank.response,Hom.pass,← Bank.see,show_here,show_see] at gain
  unfold receipt color reward
  xrtrop -triggers (tier := 0) only [gain]

theorem receipt_lower (l : a.b.Tuned L) {c : z.G.R} (m : k.f.Mod c)
    (g f H Z i d) : k.f.Mod (min 0 (a.receipt g f H L c Z i d)).val := by
  unfold receipt color
  xrtrop only [m,a.reward_nonneg g f H L Z i d,a.b.good i,(l i).paid,
    z.dim_X (s := a.b.s i) (by xtrop only [a.b.good i]),
    k.body_cap (a.b.good i) ((a.preview g f Z i d ⊓ (H i).1) ⊔ (L i).1)]

end

/-- Sweep speeds. -/
structure Speeds (a : Game k I) where
  κ : z.G.R
  pos : 0 < κ
  small : k.f.Mod κ
  live : k.f.Mod κ.val⁻¹
  α : I → z.G.R
  move (i : I) : 0 ≤ α i ∧ k.f.Mod (α i)

namespace Speeds

variable {a} (v : a.Speeds)

/-- Spread per unit time. -/
def spread := v.κ + ∑ i, v.α i * a.b.ν i

section
omit [Soundness]

@[legal] theorem legal_α : Legal v.α := legal_all _

theorem spread_mod : k.f.Mod v.spread := by
  rw [spread,Scale.R.val_add]
  apply v.small.add
  vfocus_sum; intro i; xrtrop only [v.move i,a.b.ν_bounds i]

end

/-- Instantaneous receipts and debt. -/
def bill (g f : a.Profile) (H L : a.b.State) (c : z.G.R) (Z : k.space.Sub) :=
  v.κ * k.debt Z + ∑ i, v.α i * a.avg (a.receipt g f H L c Z i)

@[legal] theorem legal_bill : Legal v.bill := by unfold bill; legal

theorem floor {L} (l : a.b.Tuned L) {c : z.G.R} (m : k.f.Mod c) (g f H Z) :
    ∃ b : z.G.R, k.f.Mod b ∧ v.κ * k.debt Z + b ≤ v.bill g f H L c Z := by
  refine ⟨∑ i, v.α i * a.avg (fun d => min 0 (a.receipt g f H L c Z i d)), ?_, ?_⟩
  · vfocus_sum; intro i; vfocus_sum
    intro d; xrtrop only [v.move i,receipt_lower l m g f H Z i d]
  · apply add_le_add le_rfl
    focus_sum; intro i; focus_sum
    exact fun _ => mul_le_mul_of_nonneg_left (min_le_right ..) (v.move i).1

/-- One profile slide. The shift identity is an endpoint difference
formula for offset expectations. -/
structure Slide (ε : z.G.R) (g f : a.Profile) (H L : a.b.State) : Prop where
  pos : 0 < ε
  small : k.f.Mod ε
  down : f ≤ g
  tune : a.Tune g
  tune' : a.Tune f
  hi : a.b.Tuned H
  lo : a.b.Tuned L
  le : L ≤ H
  shift (i : I) (F : a.b.Gate i → z.G.R) (legal : Legal F := by legal) :
    a.p i * a.mean i (fun o => F (f.gate i o) - F (g.gate i o)) =
      ε * v.α i * (F (L i)-F (H i))

namespace Slide

variable {v} {ε} {g f : a.Profile} {H L} (s : v.Slide ε g f H L)
include s

theorem change (F : a.b.State → z.G.R) (l : Legal F := by legal) :
    a.avg (fun d => F (a.state f d)) - a.avg (fun d => F (a.state g d)) =
    ε * ∑ i, v.α i * a.avg (fun d =>
      F (a.showAt g f i d (L i)) - F (a.showAt g f i d (H i))) := by
  rw [a.switch g f F]
  focus_sum; intro i; focus_sum
  intro d; rw [← mul_assoc]
  exact s.shift i (fun x => F (a.showAt g f i d x))

theorem tax (Z i) :
    a.p i * (a.tax f Z i - a.tax g Z i) =
      ε * v.α i * (a.fee Z i (L i) - a.fee Z i (H i)) := by
  rw [← s.shift i (a.fee Z i)]
  unfold Game.tax
  focus_sum; exact fun _ => rfl

variable {c e : z.G.R} {Z Y : k.space.Sub}

theorem gap (h : a.Win g c Z) (tilt : c - e = ε * v.κ)
    (y : k.Fixed Y) (le : Y ≤ Z) :
    a.value f e Y ≤ₐ[k.T.v]
      (a.value f e Z + ε * v.spread * (Z.dim-Y.dim)).val := by
  have charge :
      ((∑ i, a.p i * a.tax f Z i) - (∑ i, a.p i * a.tax f Y i)).val ≤ₐ[k.T.v]
      ((∑ i, a.p i * a.tax g Z i) - (∑ i, a.p i * a.tax g Y i) +
        ε * (∑ i, v.α i * a.b.ν i) * (Z.dim-Y.dim)).val := by
    vfocus_sum; intro i
    have r := a.fee_le h.fixed y i (L i)
    rw [Sub.leak_eq,sup_eq_left.mpr le] at r
    have t := a.fee_le y h.fixed i (H i)
    rw [Sub.leak_eq,sup_eq_right.mpr le,sub_self,mul_zero,add_zero] at t
    xrtrop only [r,t,s.tax Z i,s.tax Y i,s.pos,s.small,v.move i]
  have base := h.bound Y y
  rw [formula,formula] at base
  rw [formula,formula,spread]
  xrtrop -triggers only [charge,base,tilt]

theorem gain (h : a.Win g c Z) (m : k.f.Mod c)
    (tilt : c - e = ε * v.κ) (n : k.f.Mod e)
    (hy : a.Win f e Y) (le : Y ≤ Z) :
    (ε * v.bill g f H L c Z).val ≤ₐ[k.T.v]
      (a.net (ε*v.spread) f e Y - a.net (ε*v.spread) g c Z).val := by
  have r := h.regular m
  have up := hy.update s.tune' n le r (s.gap h tilt hy.fixed le)
  have event :
      (ε * (∑ i, v.α i * a.avg (a.receipt g f H L c Z i))).val ≤ₐ[k.T.v]
      (a.pot f c Z - a.pot g c Z).val := by
    unfold pot
    rw [s.change (fun X => a.b.pot X c Z)]
    vfocus_sum; intro i; vfocus_sum
    intro d
    xrtrop only [receipt_le s.le s.hi s.lo r g f s.tune s.tune' c i d,s.pos,s.small,v.move i]
  have ec : e ≤ c := by cash only [tilt,s.pos,v.pos]
  have debt := a.pot_decrease f c ec Z
  rw [tilt] at debt
  unfold net at up
  rw [net,net,bill]
  xrtrop -triggers (tier := 0) only [event,up,debt,a.escrow_mono s.down Z]

end Slide

end Speeds

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
