module
public import OAI.NumberTheory.RankCircuits.Hearth.Fuel
public import OAI.NumberTheory.RankCircuits.Ramp.Mask
public import OAI.NumberTheory.RankCircuits.Igneous.Giant
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Growth ScaleSeq Igneous Ramp

variable (E : EC.Env)

/-- Baseline for unary activation at the given row. -/
@[internal] def stageBase (r : Row) := -W * hlog (rowPrice E r 0) / 2

@[trop_trigger stageBase] theorem stageBase_bounds (r : Row) :
    0 ≤ stageBase E r ∧ stageBase E r ≤ J^9 := by
  have h0 : |(0:ℝˢ)| ≤ clockCap := by trop
  have t := price_small E r h0
  have p := price_log E r 0
  have v := visible_log E r h0
  unfold stageBase; trop

theorem stageBase_congr {r s : Row}
    (h : rowLevel r = rowLevel s) (b : rowBit r = rowBit s) :
    stageBase E r = stageBase E s := by simp [stageBase,rowPrice,rowRate,h,b]

theorem stageBase_drop {r s : Row}
    (h : hval (rowLevel s) = hval (rowLevel r) + 1) (b : rowBit r = rowBit s) :
    stageBase E r - stageBase E s = 3 * W * hlog (step E) := by
  have g (x : Row) : hlog (rowPrice E x 0) =
      -hlog (master E) + (6*hval (rowLevel x) : ℕˢ)*hlog (step E) +
        hlog (boost (rowBit x)) := by
    rw [rowPrice,rowRate,show hexp 0 = 1 by standardize; simp,mul_one,
      Log.div (by trop) (by trop),Log.sq,Log.mul (by trop) (by trop),
      Log.mul (by trop) (by trop),depthRate_pow,Log.pow]; ring
  rw [stageBase,stageBase,g,g,h,b]
  push_cast; ring

theorem demand_stageBase (r : Row) {t} (h : |t| ≤ clockCap) :
    |demand E r t / 2 - stageBase E r| ≤ W^5 := by
  have : 10*W^2 ≤ W^5 := by trop
  have hp : 0 ≤ W := by trop
  unfold stageBase
  cash [demand_zero_price E r h] unfold [clockCap]

namespace Fuel

open Classical in
@[internal] def nominal (f : Fuel) (E : EC.Env) :=
  stageBase E f.firstRow + if f.Multiple then stageBase E f.lastRow else 0

open Classical in
@[internal] def debit (f : Fuel) (E : EC.Env) :=
  demand E f.firstRow f.firstTime +
    if f.Multiple then demand E f.lastRow f.lastTime else 0

variable (f : Fuel)

@[simp] theorem nominal_one (r t) : (one r t).nominal E = stageBase E r := by simp [nominal]
@[simp] theorem nominal_pair (r t s u) :
    (pair r t s u).nominal E = stageBase E r + stageBase E s := by simp [nominal]
@[simp] theorem debit_one (r t) : (one r t).debit E = demand E r t := by simp [debit]
@[simp] theorem debit_pair (r t s u) :
    (pair r t s u).debit E = demand E r t + demand E s u := by simp [debit]

@[trop_trigger nominal] theorem nominal_bounds : 0 ≤ f.nominal E ∧ f.nominal E ≤ J^10 := by
  cases f using Fuel.cases <;> simp only [nominal_one,nominal_pair] <;> trop

@[simp] theorem nominal_shift (a) : (f.shift a).nominal E = f.nominal E := by
  cases f using Fuel.cases <;> simp

theorem debit_nominal (h : f.OK) : |f.debit E / 2 - f.nominal E| ≤ 2 * W^5 := by
  cases f using Fuel.cases with
  | one r t =>
    simp at h ⊢
    cash [demand_stageBase E r h]
  | pair r t s u =>
    simp at h ⊢
    cash [demand_stageBase E r h.2.1,demand_stageBase E s h.2.2]

/-- Activation baseline (half-cost). -/
@[trop_unfold] def base (f : Fuel) (E : EC.Env) := topS.res (f.nominal E)

@[legal] theorem legal_base : Legal (fun f : Fuel => f.base E) := by
  change Legal (fun f : Fuel => topS.res' (f.nominal E) (by trop))
  legal

@[simp] theorem base_shift (a) : (f.shift a).base E = f.base E := by simp [base]
theorem base_one (r t) : (one r t).base E = topS.res (stageBase E r) := by simp [base]
theorem base_pair (r t s u) :
    (pair r t s u).base E = (one r t).base E + (one s u).base E := by
  simp only [base,nominal_one,nominal_pair]; rw [Scale.res_add (by trop) (by trop)]

end Fuel
end OAI.NumberTheory.RankCircuits.Hearth
