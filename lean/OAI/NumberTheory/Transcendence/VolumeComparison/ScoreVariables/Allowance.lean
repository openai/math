module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.VariableBudget
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Delta
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.PivotStretch
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.PowerBound

/-!
# Allowance

* Both main structural costs for waves are within allowance.
  Dim estimate as SetupProof's hub bound, but now for columns;
  pay flag log.
* Delta using enlarged depth and allowance denominator.
* Sized very generously.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
  [Fintype C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  (hr : T.TestBound d N S s)

local notation "M'" => bands M Y C
local notation "Xₛ" => Q × M.port

open Real

def cash (d : Level) (N : ℝ) : ℝ := allowance N * d.R

theorem cash_high : d.R ≤ cash d N :=
  le_mul_of_one_le_left d.R_pos.le (one_le_allowance _)

theorem trunk {N : ℝ} (hN : 1 ≤ N) : 8*N ≤ allowance N := by
  rw [allowance,max_eq_right hN]
  exact mul_le_mul (by norm_num) (le_self_pow₀ hN (by decide)) (by linarith) (by norm_num)

include hr
theorem delta_cost :
    (net s N).delta d.lam (cash d N) (span T d N S)
      ≤ s.delta d.lam d.R S + 6*N/d.k := by
  rw [net,GrowthBudget.delta_puff,GrowthBudget.delta_eq,GrowthBudget.delta_eq,Fintype.sum_sum_type]
  have sl : (cord (C := C) s).slope =
      Sum.elim s.slope 0 := by
    funext j
    cases j with
    | inl j =>
      change (net s N).slope (.inl j) = s.slope j
      simp only [GrowthBudget.slope,old_slope]
    | inr c =>
      change (net s N).slope (.inr c) = 0
      simp [GrowthBudget.slope,new_slope]
  simp only [sl, span, Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_add]
  have nn := hr.one
  rw [max_eq_left (by linarith : 0 ≤ 2*N), show (cord (C := C) s).offset = s.offset from rfl]
  have h₁ := div_le_div_of_nonneg_left (mul_nonneg d.lam_pos.le s.offset_nonneg)
    d.R_pos (cash_high (N := N))
  have h₂ : ∑ c, 1 / slack T d N c ≤ 2*N/d.k := by
    refine (Finset.sum_le_card_nsmul _ _ (1/d.k) (fun c _ =>
      one_div_le_one_div_of_le d.k_pos (long_slack hr c))).trans ?_
    rw [nsmul_eq_mul,mul_one_div]
    apply div_le_div_of_nonneg_right _ d.k_pos.le
    simp
    linarith [hr.cols]
  have h₃ : d.lam*(2*N) / cash d N ≤ 4*N/d.k := by
    calc
      _ ≤ (2*(d.R/d.k))*(2*N)/d.R := by
        have := d.R_pos
        have := d.k_pos
        gcongr
        · exact d.lam_le
        · exact cash_high
      _ = _ := by
        have := d.R_pos
        field_simp; ring
  linear_combination h₁ + h₂ + h₃

omit hr in
private theorem wide (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    breadth (X × Y) = breadth X + breadth Y := by
  rw [← bits_nat, bits_prod, add_mul, bits_nat, bits_nat]

variable [Nonempty C]
private theorem cloth_width : breadth (M').port ≤ breadth M.port + N^2 := by
  change breadth ((Y → C) × M.port) ≤ _
  rw [wide,breadth_pi,add_comm,Fintype.card_coe,sq]
  gcongr
  · exact breadth_nonneg _
  · linarith [hr.one]
  · exact hr.flags
  · exact (log_le_self (by positivity)).trans hr.cols

private theorem roll_dim :
    d.lam^2 * breadth (M').port ≤ (d.R/d.k)^2 * (5*N^2) := by
  refine (mul_le_mul_of_nonneg_left (cloth_width hr) (sq_nonneg _)).trans ?_
  have hd : d.lam^2 * breadth M.port ≤ (d.R/d.k)^2 * N := hr.dim
  linear_combination hd + N^2 * (pow_le_pow_left₀ d.lam_pos.le d.lam_le 2) +
    (d.R/d.k)^2 * (le_self_pow₀ hr.one (by decide : 2 ≠ (0:ℕ)))

theorem roll_rad :
    (M').rad^2/d.R * breadth (M').port ≤ d.R*(5*N^4) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ d.R_pos]
  have r := bands_rad_le M Y (C := C) _ hr.rad hr.flag_rad
  calc
    _ ≤ (d.lam*d.k*N)^2 * breadth (M').port :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (M').rad_nonneg r _) (breadth_nonneg _)
    _ ≤ d.k^2 * N^2 * ((d.R/d.k)^2 * (5*N^2)) := by
      linear_combination (d.k^2*N^2)*(roll_dim hr)
    _ = _ := by have := d.k_pos; field_simp

omit hr in
private theorem trunk' {N : ℝ} (hN : 1 ≤ N) :
    N + 5*N^4 + N^2 ≤ allowance N ∧ 5*N^2 ≤ allowance N := by
  rw [allowance,max_eq_right hN]
  have a := le_self_pow₀ hN (by decide : (6:ℕ) ≠ 0)
  have b := pow_le_pow_right₀ hN (by decide : 4 ≤ (6:ℕ))
  have c := pow_le_pow_right₀ hN (by decide : 2 ≤ (6:ℕ))
  constructor <;> linarith

theorem funded_dim :
    d.lam^2 * breadth (M').port ≤ cash d N * d.R / d.k^2 :=
  ((roll_dim hr).trans (mul_le_mul_of_nonneg_left (trunk' hr.one).2 (sq_nonneg _))).trans
    (by rw [div_pow,cash]; exact le_of_eq (by ring))

variable [Fintype Q] [Nonempty Q]
theorem funded :
    swell M' d.R * breadth (M').port - d.R*breadth Xₛ + d.R*N ≤ cash d N := by
  rw [wide,swell,cash]
  have := d.R_pos
  linear_combination roll_rad hr + d.R * cloth_width hr + d.R * (trunk' hr.one).1 +
    d.R * breadth_nonneg Q

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
