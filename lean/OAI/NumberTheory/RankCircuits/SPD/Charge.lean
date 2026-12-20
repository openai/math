module

public import OAI.NumberTheory.RankCircuits.SPD.HChamber

/-!
# Marker charge

Sum of horizontal-axis prices. Used as base price in Freeze.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open NSA Growth

variable {n : Type*} [Fintype n] [DecidableEq n]


namespace Panel

def charge (p : Panel n) : ℝ := exp p.a * p.c.mat.trace

omit [DecidableEq n] in
theorem charge_mk (a b : ℝ) (c : SPD n) :
    (mk a b c).charge = exp a * c.mat.trace := rfl

theorem charge_sum (p : Panel n) :
    p.charge = ∑ i, p.swap.price (Pi.single i 1) := by
  simp [charge, swap, price, Matrix.trace, Finset.mul_sum]

theorem charge_nonneg (p : Panel n) : 0 ≤ p.charge := by
  rw [charge_sum]
  exact Finset.sum_nonneg fun _ _ => price_nonneg ..

theorem charge_pos [Nonempty n] (p : Panel n) : 0 < p.charge := by
  rw [charge_sum]
  exact Finset.sum_pos (fun _ _ => price_pos _ (by simp)) Finset.univ_nonempty

@[simp] theorem charge_zero : (0 : Panel n).charge = Fintype.card n := by simp [charge]

theorem charge_diag (a b : ℝ) (x : n → ℝ) : (diag a b x).charge = exp a * ∑ i, exp (x i) := by
  simp [charge,SPD.mat_diagE]

theorem charge_const (a b c : ℝ) :
    (diag a b (fun _ : n => c)).charge = Fintype.card n * exp (a+c) := by
  simp [charge_diag,Real.exp_add,mul_left_comm]

@[fun_prop] theorem continuous_charge : Continuous (charge (n:=n)) := by
  unfold charge
  fun_prop

end Panel

namespace HPanel

@[internal] def charge (p : HPanel n) : ℝˢ := hmap Panel.charge p

omit [DecidableEq n] in
@[simp] theorem charge_std (p : Panel n) : charge (std p) = std p.charge := by standardize; rfl

@[simp] theorem charge_zero : (0 : HPanel n).charge = Fintype.card n := by standardize; simp

omit [DecidableEq n] in
@[trop_trigger charge] theorem charge_nonneg (p : HPanel n) : 0 ≤ p.charge := by
  classical
  standardize; exact Panel.charge_nonneg ..

end HPanel

namespace NSA

theorem Near.pan_charge {p : HPanel n} {p₀ : Panel n} (h : Near p p₀) :
    Near p.charge p₀.charge := h.map Panel.continuous_charge.continuousAt

theorem NS.pan_charge {p : HPanel n} (h : NS p) : NS p.charge :=
  h.map Panel.continuous_charge

end NSA
end OAI.NumberTheory.RankCircuits
