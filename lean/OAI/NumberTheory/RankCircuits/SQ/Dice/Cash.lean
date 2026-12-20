/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Covariance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
variable [Soundness]

variable (g : a.Profile)

/-- Portion of sweep cash tied up in card exposures. -/
def escrow (Z : k.space.Sub) :=
  ∑ i, a.price i * a.avg (fun d => (a.b.see (a.state g d) Z i).dim)

/-- Expected through potential. -/
def pot (c : z.G.R) (Z : k.space.Sub) :=
  a.avg fun d => a.b.pot (a.state g d) c Z

/-- Net cash, including a small spread charge to cover updating the cut. -/
def net (spread : z.G.R) (f : a.Profile) (c : z.G.R) (Z : k.space.Sub) :=
  a.pot f c Z - a.escrow f Z - k.corr.c * spread * Z.dim

@[legal] theorem legal_escrow : Legal a.escrow := by unfold escrow; legal
@[legal] theorem legal_pot : Legal a.pot := by unfold pot; legal
@[legal] theorem legal_net : Legal a.net := by unfold net; legal

theorem escrow_mono {f g} (h : f ≤ g) (Z) : a.escrow f Z ≤ a.escrow g Z := by
  unfold escrow
  focus_sum; intro i
  focus_sum
  exact fun d => mul_le_mul_of_nonneg_left
    (Sub.dim_mono (a.b.see_mono (a.state_mono h d) le_rfl i)) (a.price_ok i).1.le

section
omit [Soundness]

/-- Pass during grade to the sky at a tighter cut. -/
def exit (Z Y : k.space.Sub) (L : a.b.State) :=
  (z.ev k.B k.W.v).pass (a.b.run L Z) Y

@[legal] theorem legal_exit : Legal a.exit := by unfold exit; legal

variable {Z Y : k.space.Sub}

theorem exit_mono {L H} (h : L ≤ H) : a.exit Z Y L ≤ a.exit Z Y H :=
  Hom.pass_mono _ (a.b.run_mono h le_rfl) le_rfl

theorem stop_run (le : Y ≤ Z) (L) :
    (z.ev k.B k.W.v).stop (a.b.run L Z) Y = a.b.run L Y := by
  apply le_antisymm
  · exact a.b.le_run.mpr ⟨inf_le_right,fun i =>
      (Hom.image_mono _ inf_le_left).trans (a.b.meet L Z i)⟩
  · exact le_inf (a.b.run_mono le_rfl le) (a.b.sub ..)

theorem exit_dim (le : Y ≤ Z) (L) :
    (a.exit Z Y L).dim = Y.dim + (a.b.run L Z).dim - (a.b.run L Y).dim := by
  unfold exit; rw [← a.stop_run le]
  cash only [(z.ev k.B k.W.v).dim_stop_pass (a.b.run L Z) Y]

theorem exit_leak (le : Y ≤ Z) (L H) (i) (away : ∀ j, j ≠ i → L j ≤ H j) :
    (a.exit Z Y L).leak (a.exit Z Y H) ≤
      (a.b.see L Z i).dim - (a.b.see L Y i).dim := by
  let N := a.b.put i ⊥ L
  have c : a.b.Change i N L := a.b.change_put bot_le
  have nil : (N i).1 = ⊥ := by unfold N; rw [Bank.put_here]; rfl
  have nh : N ≤ H := fun j => by
    by_cases e : j = i
    · subst j; unfold N; rw [Bank.put_here]; exact bot_le
    · exact (c.le j).trans (away j e)
  have dim (P) : (a.b.run N P).dim + (a.b.see L P i).dim = (a.b.run L P).dim := by
    have h := (k.enter (a.b.s i)).dim_stop_pass (a.b.run L P) (N i).1
    rw [c.stop,nil,Hom.pass,sup_bot_eq,Sub.dim_bot,add_zero] at h
    exact h
  refine (Sub.leak_anti_right _ (a.exit_mono nh)).trans ?_
  rw [Sub.leak_eq,sup_eq_left.mpr (a.exit_mono c.le),a.exit_dim le,a.exit_dim le]
  cash only [dim Z,dim Y]

end

variable {Z Y : k.space.Sub}

theorem escrow_pays (le : Y ≤ Z) :
    a.penalty (fun d => a.exit Z Y (a.state g d)) ≤
      a.escrow g Z - a.escrow g Y := by
  unfold penalty escrow
  focus_sum; intro i
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (a.price_ok i).1.le
  focus_sum; intro d
  focus_sum
  exact fun o => a.exit_leak le _ _ i (fun _ ne => a.state_other g ne o d)

variable {a g} {c : z.G.R}

/-- Cash cannot fall when updating to the optimizing cut,
provided the value gap can be covered by the spread. -/
theorem Win.update (h : a.Win g c Y) (tune : a.Tune g) (hc : k.f.Mod c)
    (le : Y ≤ Z) {C} (r : k.Regular C Z)
    {s : z.G.R}
    (gap : a.value g c Y ≤ₐ[k.T.v] (a.value g c Z + s*(Z.dim-Y.dim)).val) :
    a.net s g c Z ≤ₐ[k.T.v] a.net s g c Y := by
  let P d := a.exit Z Y (a.state g d)
  have p : Legal P := by legal
  have graded : (a.pot g c Z + k.corr.c * a.value g c Z + a.value g c Y).val ≤ₐ[k.T.v]
      (a.pot g c Y + k.corr.c * a.value g c Y +
        a.avg (fun d => a.b.pay (a.masks g d) c (P d))).val := by
    unfold pot value; vfocus_sum; intro d
    have e := Bank.eval_grade (a.support g d) c ((a.tuned g tune d).safe r) (h.regular hc).safe
    rw [a.stop_run le] at e
    unfold Bank.pot masks P exit
    unfold masks at e
    xrtrop (tier := 0) only [e]
  have cov := h.cov (by xtrop only [hc]) p
  have paid : a.penalty P ≤ _ := a.escrow_pays g le
  unfold adapt at cov
  unfold net
  xrtrop only [graded,cov,paid,k.c_bounds,gap]

variable (a g c)

theorem pot_decrease {e} (h : e ≤ c) (Z) :
    a.pot g c Z + (c-e) * k.debt Z ≤ a.pot g e Z := by
  unfold pot
  focus_sum
  intro d
  rw [a.b.pot_tilt _ c e,k.debt_eq]
  cash only [h,Sub.dim_mono (a.b.sub (a.state g d) Z)]

/-! ## Endpoint cost -/

section
omit [Soundness]

/-- Initial exposure budget. -/
def budget := ∑ i, a.price i * a.b.μ i

theorem budget_mod : k.f.Mod a.budget := by
  unfold budget; vfocus_sum
  intro i; xrtrop only [a.price_ok i,a.b.μ_bounds i]

end

theorem escrow_le (Z) : a.escrow g Z ≤ a.budget := by
  unfold escrow budget
  focus_sum; intro i
  focus_sum; intro d
  apply mul_le_mul_of_nonneg_left _ (a.price_ok i).1.le
  rw [Bank.μ,← z.dim_X (by trop only [a.b.good i])]
  exact Sub.dim_le _

@[simp] theorem net_bot (s) : a.net s g c ⊥ = 0 := by
  have h : a.pot g c ⊥ = 0 := by
    unfold pot; focus_sum
    exact fun _ => Bank.pot_bot ..
  have e : a.escrow g ⊥ = 0 := by
    unfold escrow
    focus_sum; intro i
    focus_sum; intro d; rw [Bank.see_bot]; simp
  rw [net, h, e]; simp

theorem initial (top : ∀ i o, g.gate i o = ⊤)
    {s : z.G.R} (small : k.f.Tiny (s.val * k.W.v)) :
    -a.net s g c ⊤ ≤ₐ[k.f.v] a.budget.val := by
  have lower : 0 ≤ₐ[k.W.v] a.pot g c ⊤ := by
    unfold pot; vfocus_sum; intro d
    rw [show a.state g d = ⊤ by funext i; simp [state,top],
      a.b.pot_tilt _ 0 c,Bank.pot_top,Bank.run_top,← k.debt_eq,k.debt_top,mul_zero,add_zero]
    xrtrop only [(k.clean_top (le_refl 0) (by trop)).toRegular.baseline]
  rw [net,Sub.dim_top,mul_comm k.corr.c,mul_assoc,k.c_space,
    z.dim_V k.exp_width]
  xrtrop only [small,lower,a.escrow_le g ⊤]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
