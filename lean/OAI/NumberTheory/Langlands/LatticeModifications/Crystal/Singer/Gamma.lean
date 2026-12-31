module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The integer-shape gamma tail. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open Filter
open scoped Topology

def poly (d : ℕ) (g : ℝ) := ∑ i ∈ Finset.range (d + 1), g ^ i / i.factorial

def gamma (d : ℕ) (g : ℝ) := Real.exp (-g) * poly d g

variable (d : ℕ)

theorem exp_mul_gamma (g : ℝ) : Real.exp g * gamma d g = poly d g := by
  rw [gamma, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem poly_zero_degree (g : ℝ) : poly 0 g = 1 := by simp [poly]

theorem poly_succ (g : ℝ) :
    poly (d + 1) g = poly d g + g ^ (d + 1) / (d + 1).factorial :=
  Finset.sum_range_succ _ _

theorem poly_nonneg {g} (hg : 0 ≤ g) : 0 ≤ poly d g := by unfold poly; positivity

theorem poly_pos {g} (hg : 0 ≤ g) : 0 < poly d g := by
  induction d with
  | zero => rw [poly_zero_degree]; exact zero_lt_one
  | succ n ih => rw [poly_succ]; positivity

@[simp] theorem gamma_zero : gamma d 0 = 1 := by
  simp [gamma, poly, Finset.sum_range_succ']

theorem poly_deriv (g : ℝ) :
    HasDerivAt (poly d) (poly d g - g ^ d / d.factorial) g := by
  induction d with
  | zero =>
    simp [funext poly_zero_degree]
    exact hasDerivAt_const _ _
  | succ n ih =>
    rw [funext (poly_succ n)]
    have hn : (0:ℝ) < n.factorial := by positivity
    convert! ih.add ((hasDerivAt_pow (n+1) g).div_const (n+1).factorial) using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem gamma_deriv (g : ℝ) :
    HasDerivAt (gamma d) (-Real.exp (-g) * (g ^ d / d.factorial)) g := by
  convert! ((hasDerivAt_id' g).neg.exp.mul (poly_deriv d g)) using 1
  simp only [Pi.neg_apply]
  ring

@[fun_prop] theorem continuous_gamma : Continuous (gamma d) :=
  continuous_iff_continuousAt.mpr (fun g ↦ (gamma_deriv d g).continuousAt)

theorem gamma_nonneg {g} (hg : 0 ≤ g) : 0 ≤ gamma d g :=
  mul_nonneg (Real.exp_pos _).le (poly_nonneg _ hg)

theorem gamma_drop {g h : ℝ} (hg : 0 ≤ g) (hle : g ≤ h) :
    0 ≤ gamma d g - gamma d h ∧
    gamma d g - gamma d h ≤
      (Real.exp (-g) - Real.exp (-h)) * (h ^ d / d.factorial) := by
  obtain rfl|hl := hle.eq_or_lt
  · simp
  obtain ⟨z, hz, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (gamma d) (fun g ↦ -Real.exp (-g) * (g ^ d / d.factorial)) hl
    (continuous_gamma d).continuousOn (fun x _ ↦ gamma_deriv d x)
    (fun x ↦ Real.exp (-x)) (fun x ↦ -Real.exp (-x)) (by fun_prop)
    (fun x _ ↦ by simpa using (hasDerivAt_id' x).neg.exp)
  have heq : gamma d g - gamma d h =
      (Real.exp (-g) - Real.exp (-h)) * (z ^ d / d.factorial) := by
    apply mul_left_cancel₀ (Real.exp_pos (-z)).ne'
    linear_combination -e
  have hn : 0 ≤ Real.exp (-g) - Real.exp (-h) := by exact sub_nonneg.mpr (by gcongr)
  have h0 := hg.trans hz.1.le
  rw [heq]
  constructor
  · positivity
  · gcongr; exact hz.2.le

theorem gamma_le_one {g : ℝ} (hg : 0 ≤ g) : gamma d g ≤ 1 :=
  (sub_nonneg.mp (gamma_drop d le_rfl hg).1).trans_eq (gamma_zero d)

theorem tendsto_gamma_mul_pow (k : ℕ) :
    Tendsto (fun g ↦ gamma d g * g ^ k) atTop (𝓝 0) := by
  simp_rw [gamma, poly, Finset.mul_sum, Finset.sum_mul]
  have h (i : ℕ) : Tendsto (fun g ↦ Real.exp (-g) * (g ^ i / i.factorial) * g ^ k)
      atTop (𝓝 0) := by
    convert (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (i+k)).div_const
      (i.factorial : ℝ) using 1
    · ext; ring
    · simp
  simpa using tendsto_finsetSum (Finset.range (d+1)) (fun i _ ↦ h i)

theorem tendsto_gamma : Tendsto (gamma d) atTop (𝓝 0) := by
  simpa using tendsto_gamma_mul_pow d 0

theorem tendsto_poly :
    Tendsto (fun g ↦ poly d g / g ^ d) atTop (𝓝 (1 / d.factorial)) := by
  induction d with
  | zero => simpa only [poly_zero_degree, pow_zero, Nat.factorial_zero, Nat.cast_one] using
      (tendsto_const_nhds (x := (1/(1:ℝ))) (f := (atTop (α := ℝ))))
  | succ n ih =>
    refine (zero_add (1 / ((n+1).factorial : ℝ))) ▸ ?_
    refine ((ih.div_atTop tendsto_id).add_const _).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with g hg
    rw [poly_succ, pow_succ, id_eq]
    field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
