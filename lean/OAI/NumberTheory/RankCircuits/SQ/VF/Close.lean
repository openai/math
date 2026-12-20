/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.VF.Account

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Trio

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} (q : k.Trio)
variable [Soundness]
variable (u : q.game.Run) (d : pile → q.game.game.D)


omit [Soundness] in
def bundle (H : q.High) (L : ∀ i, q.Low i) : q.game.Cards :=
  fan H L

private theorem cost_eq (P : k.space.Flag) (Y : q.game.Cards) (b : ∀ i, (Y i).box q.A) :
    q.game.totalCost u.x.T P Y =
    q.objective (u.target high) (fun i => u.target (low i))
      P (Y high) (fun i => Y (low i)) := by
  simp only [Sweep.totalCost,
    fun i => q.game.fullTerm i (b i) (u.target_box i) (q.whole i),pile_sum]
  rw [← add_assoc]
  rfl

omit [Soundness] in
private theorem team_bundle {P H L} (t : q.Team P H L) :
    (∀ i, (q.bundle H L i).box q.A) ∧ q.game.Team P (q.bundle H L) := by
  have b : ∀ i, (q.bundle H L i).box q.A := fan t.boxH t.boxL
  have le : q.A ≤ q.game.A := le_trans (show q.A ≤ q.A+2 by cash) q.game.room
  exact ⟨b, .mk (t.box.mono le) t.portraitH.fixed
    (fun i => (b i).mono le) (fan t.portraitH t.portraitL)⟩

variable [Tight]

theorem response (pd : u.Paid) (sel : u.Select d) :
    q.Response (u.target high) (fun i => u.target (low i))
      u.Z (u.roster d high) (fun i => u.roster d (low i)) where
  box := u.box
  boxH := u.answer_box _ _
  boxL _ := u.answer_box _ _
  portraitH := u.portrait pd high (d high)
  portraitL i := u.portrait pd (low i) (d (low i))
  grid := q.public_on u.grid u.box
  gridH := q.public_on (u.answer_grid _ _) (u.answer_box _ _)
  gridL _ := q.public_on (u.answer_grid _ _) (u.answer_box _ _)
  clean := by
    refine ⟨u.fits, fun t => ?_⟩
    have c := (u.clean pd).cut t
    exact ⟨c.toRegular.mono q.cap_bound.1 q.cap_bound.2, c.mod_debt⟩
  optimal P H L t x lo hi := by
    obtain ⟨b,m⟩ := q.team_bundle t
    have e := u.wins d pd m x lo hi
    rw [q.cost_eq u _ (u.roster d) (fun _ => u.answer_box _ _),q.cost_eq u P _ b] at e
    exact e
  euler := by
    obtain ⟨c,n,b,e⟩ := q.account u d pd sel
    refine ⟨c,n,b,?_⟩
    simp only [Sweep.Run.spend,pile_sum,Sweep.Run.expense,
      fun i => u.reply_eq (q.whole i),Scale.R.val_sub,q.purse_eq] at e
    rw [← two_sum, Finset.sum_add_distrib,two_sum,two_sum,← add_assoc,add_assoc (q.κ * _)]
    exact e

end OAI.NumberTheory.RankCircuits.SQ.Setup.Trio

namespace OAI.NumberTheory.RankCircuits.SQ

open Square Setup Setup.Trio NSA
open scoped Classical

set_option synthInstance.maxSize 4096

/-- Seam discharged. -/
theorem vfSweep [Soundness] [Tight] : VFSweep where
  sweep := by
    intro z k q I hI H L lh ll
    let T := fun b => q.bundle (H b) (L b)
    have swap : Legal (fun i b => T b i) := Deck.legal_pi (fan lh ll)
    obtain ⟨u,d,lu,ld,ok⟩ := q.game.family T (by
      change Legal (fun b i => (fun j t => T t j) i b)
      legal)
    have l (i) : Legal (fun b => (u b).roster (d b) i) := by unfold Sweep.Run.roster; legal
    refine ⟨(fun b => (u b).Z), _, (fun b i => (u b).roster (d b) (Trio.low i)),
      ?_, l Trio.high, (fun i => l (Trio.low i)), ?_⟩
    · show Legal (fun b => (u b).Z)
      legal
    intro b h t
    have tg : ∀ i, q.Target (q.game.s i) (T b i) := fan h t
    have eq : (u b).target = T b := funext fun i =>
      (ok b).2 i (q.target_on i (tg i).grid)
    have pd : (u b).Paid := by
      intro i
      change k.PaidFlag _ ((u b).target i)
      rw [eq]; exact (tg i).paid
    have r := q.response (u b) (d b) pd (ok b).1
    rw [eq] at r
    exact r

end OAI.NumberTheory.RankCircuits.SQ
