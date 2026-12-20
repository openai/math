/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Winter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable {t : Tableau k I}

variable (s : t.Study)


/-- Pool return for a main-to-anchor pair. -/
def chip (i j) := s.u.highPrize s.draw (main i) (anchor j)

theorem summer_low :
    t.ridge.summer s.u s.draw ≤ₐ[t.m.v] 0 := by
  have h := t.ridge.summer_bound s.u s.draw
  have a : t.m.Tiny (∑ j, t.game.activation (t.ridge.lo j) *
                              (t.game.s (t.ridge.lo j)).mu) :=
    tiny_sum _ (fun j => t.short_a j)
  have b := mod_finset_sum Finset.univ (fun i _ => t.pool_height i)
  xtrop

theorem loss_low :
    (t.ridge.loss s.u s.draw s.chip).val ≤ₐ[t.m.v] 0 := by
  simp only [Sweep.Ridge.loss,val_sum]
  focus_sum; intro i; focus_sum; intro j
  have d := t.link i j
  have b := s.u.high_short s.draw s.paid d.link (t.tall i j)
  change (s.u.shortage s.draw (main i) (anchor j)
    (s.u.highPrize s.draw (main i) (anchor j))).val ≤ₐ[t.m.v] 0
  rw [rate_ha,span_eq] at b
  xtrop only [b,d.clear]

theorem chip_size (i j) : t.m.Mod (s.chip i j).val := by
  have b : s.chip i j ≼ t.game.A₀ ^ 2 := s.u.prize_bound _ _ _
  xrtrop only [b,t.game.A₀_ok,t.span_eq]

/-- Study expense. -/
def out (l) := t.game.alpha l * (s.u.expense l (s.draw l)).val

/-- Main charge, before pool returns. -/
def charge (i) :=
  t.vw i * ((k.energy (t.s i) (s.C i)).val - (k.energy (t.s i) (s.T i)).val)

/-- Weighted return per main. -/
def bounty (i) :=
  (t.vw i * t.lam) * (s.chip i false).val + (t.vw i * t.b) * (s.chip i true).val

theorem bounty_mod (i) : t.m.Mod (s.bounty i) := by
  unfold bounty; xtrop only [s.chip_size i false,s.chip_size i true]

theorem main_out (i) : s.out (main i) =ₐ[t.m.v] s.charge i := by
  unfold out Sweep.Run.expense
  rw [speed_eq,Scale.R.val_sub]
  change t.α i * (((k.body (t.s i) 0).dg (s.T i)).val -
    ((k.body (t.s i) 0).dg (s.C i)).val) =ₐ[t.m.v] _
  unfold charge vw
  xtrop +cash only [k.energy_degree (t.good_f i) (s.T i),k.energy_degree (t.good_f i) (s.C i)]

theorem anchor_out (j) :
    s.out (anchor j) =ₐ[t.m.v] t.peg j * (t.horiz (s.Pa j) - t.horiz (s.D j)) := by
  rw [out,Sweep.Run.expense,s.u.reply_eq (t.whole j),Scale.R.val_sub,← t.peg_eq j]
  change t.game.alpha (anchor j) *
    (((k.body t.a 0).dg (s.D j)).val - ((k.body t.a 0).dg (s.Pa j)).val) =ₐ[t.m.v]
    t.game.alpha (anchor j) * t.a.nu * _
  unfold horiz
  xtrop +cash only [t.game.speed_ok (anchor j),
    k.horiz_degree t.good_anchor_f (s.D j),k.horiz_degree t.good_anchor_f (s.Pa j)]

theorem spend_lower :
    (∑ i, s.charge i) - t.τ * t.ε ^ 2 ≲[t.ε ^ 2] s.u.spend s.draw := by
  have h : (∑ i, s.out (main i)) =ₐ[t.m.v] ∑ i, s.charge i := by
    focus_sum; exact s.main_out
  have a (j) : -(t.share j) * t.ε ^ 2 ≲[t.ε ^ 2] s.out (anchor j) := by
    xtrop only [s.anchor_out j,(s.pose j).bill (s.Pa j) (s.Pa_box j) (s.Pa_near j)]
  have f := a false
  have g := a true
  simp only [share] at f g
  change _ ≲[_] t.game.kappa * (k.deficit s.Z).val + ∑ i, s.out i
  rw [stack_sum]
  xrtrop +cash only [h,f,g,t.game.tilt_ok,(s.AP true).fixed.deficit_nonneg]

theorem purse_eq : t.ridge.purse s.chip = ∑ i, s.bounty i := by
  unfold Sweep.Ridge.purse
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, t.game.rate (main i) (anchor j) * _) = _
  simp only [rate_ha,Fintype.sum_bool,bounty,peg]
  rw [add_comm]

/-- Admissible stops to fund shipments. -/
def Funded (k : Setup z) (stop : Finset HPrime) :=
  ∀ p ∈ stop, p ∈ k.roof.pays ∧ p.num ≼ 1

omit [Soundness] [Tight] in
theorem empty_funded : Funded k ∅ := by simp [Funded]

def stash (stop) := (t.ridge.stash s.u stop).val

theorem stash_nn (stop) : 0 ≤ s.stash stop := by
  suffices 0 ≤ t.ridge.stash s.u stop by unfold stash; xrtrop
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (by xrtrop only [t.game.α_ok (t.ridge.hi i)])
      (Finset.sum_nonneg (fun p _ => s.u.fund_nonneg _ p)))

theorem cashout {stop} (f : Funded k stop) :
    (∑ i, s.charge i) + (∑ i, s.bounty i) + s.stash stop
      ≲[t.ε ^ 2] t.τ*t.ε ^ 2 + 2*t.J + s.winter := by
  have c := t.ridge.cashout s.u s.draw s.chip s.paid s.select stop f
  rw [s.purse_eq] at c
  unfold stash winter
  xtrop +cash only [s.spend_lower,c,t.stipend,s.summer_low,s.loss_low]

theorem charge_lo (i) : t.m.Mod (min (s.charge i) 0) := by
  unfold charge
  xtrop only [(s.target i).cost,k.energy_lower (by xtrop) (t.good_m i) (s.C_fits i)]

theorem charge_hi : t.m.Mod (max (∑ i, s.charge i) 0) := by
  xtrop only [s.cashout empty_funded,s.stash_nn ∅,s.winter_bound,
    show t.m.Mod (∑ i, s.bounty i) from mod_finset_sum _ (fun i _ => s.bounty_mod i)]

theorem C_energy (i) : t.m.Mod (k.energy (t.s i) (s.C i)).val := by
  have h := recover_mod s.charge_lo s.charge_hi i
  unfold charge at h
  xtrop only [h,(s.target i).cost]

theorem C_afford (i) : t.game.Affordable t.m (main i) (s.C i) :=
  ⟨s.C_fits i,s.C_paid i,s.C_energy i⟩

theorem stash_mod {stop} (f : Funded k stop) : t.m.Mod (s.stash stop) := by
  xtrop only [s.cashout f,s.stash_nn stop,s.winter_bound,
    lower_sum s.charge_lo Finset.univ,
    show t.m.Mod (∑ i, s.bounty i) from mod_finset_sum _ (fun i _ => s.bounty_mod i)]

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
