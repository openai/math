/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.VF.Pile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Trio

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} (q : k.Trio)


private theorem stipend_bound :
    (∑ i, q.game.stipend i) ≼₊
      q.pH * (k.tax q.H + q.κ * q.A * q.H.mu) +
      (both fun i => q.pL i * (k.tax (q.L i) + q.κ * q.A * (q.L i).mu)) := by
  suffices
      (∑ i, q.game.stipend i) ≼₊
      ∑ i, q.game.activation i *
        (k.tax (q.game.s i) + q.κ * q.A * (q.game.s i).mu) by
    simp only [pile_sum, activation_high, activation_low] at this ⊢; exact this
  focus_sum; intro i
  rw [Sweep.stipend,show q.game.A = 24*q.A by rfl,show q.game.kappa = q.κ by rfl]
  xtrop only [q.game.active_ok i,q.game.j_ok i,q.cap,q.tilt]

variable [Soundness]
variable (u : q.game.Run) (d : pile → q.game.game.D)

private theorem winter_bound :
    q.ridge.winter u d ≼₊ q.pH * q.H.mu * q.pH * q.H.nu := by
  have e := q.ridge.winter_bound u d
  rw [Fintype.sum_unique,Fintype.sum_unique,
    show q.ridge.hi default = high by rfl,q.activation_high] at e
  rw [mul_assoc (q.pH * q.H.mu)]
  exact e

private theorem summer_bound :
    q.ridge.summer u d ≼₊
      (both fun i => q.pL i * (q.L i).mu) *
      (q.pH*q.H.nu + both fun i => q.pL i * (q.L i).nu) := by
  have e := q.ridge.summer_bound u d
  simp only [show q.ridge.lo = low by rfl,pile_sum,two_sum,
    activation_low,activation_high] at e
  exact e

def tickets (_ : Unit) (i) := u.lowPrize d high (low i)

private theorem loss_bound [Tight] (pd : u.Paid) :
    (q.ridge.loss u d (q.tickets u d)).val ≼₊
      q.pH * q.H.mu * (both fun i => q.pL i * (q.L i).nu * HitSide.lo.error (q.L i) q.H) := by
  rw [Sweep.Ridge.loss,Fintype.sum_unique,val_sum,← two_sum]
  focus_sum; intro i
  have e : (u.shortage d high (low i) (q.tickets u d () i)).val ≼₊
           q.αH * q.αL i * q.H.mu * (q.L i).nu * HitSide.lo.error (q.L i) q.H * (24*q.A)^2 :=
    u.low_short d pd (q.ridge.link () i) (q.whole _) (q.tall i)
  change (u.shortage d high (low i) (q.tickets u d () i)).val ≼₊ _
  rw [pH,pL]; xtrop only [e,q.cap,q.coefH,q.coefL i]

theorem account [Tight] (pd : u.Paid) (sel : u.Select d) :
    ∃ c : ℝˢ, 0 ≤ c ∧ c ≼ 1 ∧ u.spend d + q.ridge.purse (q.tickets u d) ≤ₐ[k.g.v] c * q.error := by
  have pad :
      (∑ i, q.game.stipend i) + q.ridge.winter u d + q.ridge.summer u d +
       (q.ridge.loss u d (q.tickets u d)).val ≼₊ q.error := by
    unfold error
    xtrop only [q.stipend_bound,q.winter_bound u d,q.summer_bound u d,q.loss_bound u d pd]
  have e := q.ridge.cashout u d (q.tickets u d) pd sel ∅ (by simp)
  have stash : q.ridge.stash u ∅ = 0 := by simp [Sweep.Ridge.stash]
  rw [stash,Scale.R.val_zero,add_zero] at e
  generalize u.spend d + q.ridge.purse (q.tickets u d) = x at e ⊢
  generalize
    (∑ i, q.game.stipend i) + q.ridge.winter u d + q.ridge.summer u d +
      (q.ridge.loss u d (q.tickets u d)).val = y at e pad
  exact ⟨|y| / q.error, by xtrop only [pad], by xtrop only [pad],
    by xtrop +cash only [pad,e]⟩

private theorem ticket_eq (i) :
    (q.tickets u d () i).val =
      (q.through i (u.roster d (low i)) (u.target high) -
       q.through i (u.target (low i)) (u.target high) +
       ((u.roster d (low i)).nd (u.target (low i))).val ^ 2) / 2 := by
  rw [tickets,Sweep.Run.lowPrize,Sweep.Run.prize,Sweep.Run.pendulum,
    u.reply_eq (q.whole _),Flag.nd₁_self,mul_zero,add_zero,← add_div]
  simp only [Scale.R.val_div,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_pow,
    Scale.R.val_ofNat]
  rfl

theorem purse_eq :
    q.ridge.purse (q.tickets u d) =
    (both fun i =>
      q.αH * q.αL i * q.H.mu * (q.L i).nu *
        (q.through i (u.roster d (low i)) (u.target high) -
         q.through i (u.target (low i)) (u.target high) +
         ((u.roster d (low i)).nd (u.target (low i))).val ^ 2) / 2) := by
  rw [Sweep.Ridge.purse,Fintype.sum_unique,← two_sum]
  focus_sum; intro i
  rw [q.ticket_eq,← mul_div_assoc]
  rfl

end OAI.NumberTheory.RankCircuits.SQ.Setup.Trio
