module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CenterPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AxFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Lined
import OAI.NumberTheory.Langlands.FuelPi
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-!
# Mounted price
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

open Entangle

abbrev Sleeve.Fields {X : C} (l : Sleeve S X) := ∀ i : Fin l.n, l.F.Cell i

namespace Sleeve.Lined
variable {X : C} {l : Sleeve S X}
variable {ι : Type} [Fintype ι]
variable (h : l.Lined) (p : Frame M ι l.s.slot)

abbrev src : Chart (Sb X) ι := expose h.sheet p

def mount : Chart (Sb X) ι := (h.src p).center

lemma grade : (h.mount p).IsGrade l.F := h.regular

def high : Chart l.Fields ι := (h.mount p).grade l.F (h.grade p)

def low : Chart l.Fields ι := (h.mount p).centerGrade l.F (h.grade p)

def rentH := rent (h.src p) M.kappa (S.chargeForm l.s.r p) .one

def rentL := rent (h.src p) M.kappa (S.chargeForm l.s.r p) l.F

lemma base (A) : baseRate (h.src p) A = M.eval l.mean (M.focus p A) := by
  simp only [mean, M.smul_eval,baseRate,Sb.rk_top]
  rfl

lemma srcFee (i A) : (h.src p).θ l.F i A = M.eval (l.slope i) (M.focus p A) := by
  rw [Chart.θ,slope,M.smul_eval,M.sub_eval]; rfl

lemma amount (i) (m : l.F.mass i ≠ 0) (A) :
    (h.mount p).θ l.F i A = M.eval (l.slope i) (M.focus p A) - M.eval l.mean (M.focus p A) := by
  rw [← h.base p, ← h.srcFee p]
  exact mul_left_cancel₀ m (centerFee ..)

lemma income (u A) :
    (h.mount p).deg u A = l.d (M.focus p A) u - rk u * M.eval l.mean (M.focus p A) := by
  rw [mount,center_val,h.base]; rfl

lemma width_mounted (A) :
    (h.mount p).gW l.F A = l.fare (M.focus p A) (- M.eval l.mean (M.focus p A)) := by
  rw [Chart.gW,fare]
  congr 1
  funext u
  rw [Chart.d,h.income]; ring

lemma yield (i) (x : l.F.Cell i) (A) :
    ((h.mount p).cell l.F (h.grade p) i).deg x A =
      (l.priceV i (M.focus p A)).d x + rk x * (h.mount p).θ l.F i A := by
  change (h.mount p).deg x.val A - (h.mount p).deg (l.F.lo i) A =
    (l.d _ x.val - l.d _ _ - _ * rk x) + _
  rw [h.income,h.income]
  by_cases m : l.F.mass i = 0
  · have e : rk x = 0 := le_antisymm ((rk_mono le_top).trans_eq m) (rk_nonneg _)
    rw [e]
    rw [RankIcc.rk_eq, sub_eq_zero] at e
    rw [e]; ring
  · rw [h.amount p i m,RankIcc.rk_eq]; ring

lemma dividend (i) (x : l.F.Cell i) (A) :
    ((h.mount p).cell l.F (h.grade p) i).center.deg x A =
      (l.priceV i (M.focus p A)).d x := by
  rw [center_val,h.yield]
  exact add_sub_cancel_right _ _

lemma low_d (x A) : (h.low p).deg x A = ∑ i, (l.priceV i (M.focus p A)).d (x i) := by
  simp only [low,Chart.centerGrade,Chart.pi, LinearMap.sum_apply,h.dividend]

lemma high_d (x A) : (h.high p).deg x A = (h.low p).deg x A +
    ∑ i, rk (x i) * (h.mount p).θ l.F i A := by
  rw [h.low_d]
  simp only [high,Chart.grade,Chart.pi, LinearMap.sum_apply,h.yield, Finset.sum_add_distrib]

variable {A : Test ι}

lemma low_w (hA : A ∈ tests ι) : (h.low p).w A = l.tension (M.focus p A) := by
  rw [tension_eq,Chart.w,show (h.low p).d A = _ from funext fun x => h.low_d p x A]
  exact fuel_pi (h.isRawV (M.psd_focus p hA))

lemma high_w (hA : A ∈ tests ι) : (h.high p).w A = (h.mount p).gW l.F A := by
  have e : (h.high p).d A = fun x => ∑ i, ((h.mount p).cell _ (h.grade p) i).d A (x i) := by
    funext x
    simp only [high,Chart.grade,Chart.pi,Chart.d,LinearMap.sum_apply]
  rw [Chart.w,e]
  exact fuel_pi fun i => ((h.mount p).cell _ (h.grade p) i).raw hA

lemma high_wReal (hA : A ∈ tests ι) (hf : (h.low p).w A ≠ ⊤) :
    ((h.high p).w A).toReal = ((h.low p).w A).toReal + (h.mount p).g l.F A A := by
  rw [h.low_w p hA] at hf ⊢
  rw [h.high_w p hA,h.width_mounted,h.fare_real (M.psd_focus p hA) hf,Chart.g_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases m : l.F.mass i = 0
  · simp [m]
  rw [h.amount p i m]; ring

lemma delta : rent (h.mount p) M.kappa (h.rentH p) l.F = h.rentL p :=
  centerRent _ _ _ _

variable [EnergyTheory.{0}] (ax : S.RealAX Booth.laws)
include ax

lemma ax_mount : AX (h.mount p) M.kappa (h.rentH p) :=
  ax_center _ (exposeAX _ _ ax)

variable (g : (h.mount p).Good l.F)
include g

lemma ax_high : AX (h.high p) M.kappa (h.rentH p) :=
  EnergyTheory.grade (h.ax_mount p ax) g

lemma ax_low : AX (h.low p) M.kappa (h.rentL p) := by
  rw [← h.delta]
  exact EnergyTheory.centerGrade (h.ax_mount p ax) g

end Sleeve.Lined

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
