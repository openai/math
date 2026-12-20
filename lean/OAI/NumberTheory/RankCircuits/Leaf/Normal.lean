module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Hinge profiles under Gaussian scores. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Normal
open ProbabilityTheory MeasureTheory

def owe (σ a : ℝ) := ∫ x, max (σ*x+a) 0 ∂gaussianReal 0 1

def tail (σ a : ℝ) := Real.sqrt (∫ x, (max (σ*x+a) 0)^2 ∂gaussianReal 0 1)


local notation "μ" => gaussianReal 0 1

variable (σ a τ b : ℝ)

theorem owe_nonneg : 0 ≤ owe σ a := integral_nonneg fun _ => le_max_right ..

theorem tail_nonneg : 0 ≤ tail σ a := Real.sqrt_nonneg _

theorem tail_sq : tail σ a ^ 2 = ∫ x, (max (σ*x+a) 0)^2 ∂μ :=
  Real.sq_sqrt <| integral_nonneg fun _ => sq_nonneg _

theorem owe_zero : owe 0 a = max a 0 := by simp [owe]

theorem tail_zero : tail 0 a = max a 0 := by
  simp [tail, Real.sqrt_sq (le_max_right a 0)]

private theorem x_mem : MemLp (fun x => x) 2 μ := by
  change MemLp id 2 μ
  simpa [id] using memLp_id_gaussianReal («μ»:=0) (v:=1) 2

theorem hinge_mem : MemLp (fun x => max (σ*x+a) 0) 2 μ :=
  ((x_mem.const_mul σ).add (memLp_const a)).sup (memLp_const 0)

private theorem hinge_add (x : ℝ) :
    max ((σ+τ)*x+(a+b)) 0 ≤ max (σ*x+a) 0 + max (τ*x+b) 0 := by
  refine max_le ?_ (add_nonneg (le_max_right ..) (le_max_right ..))
  rw [add_mul, add_add_add_comm]
  exact add_le_add (le_max_left ..) (le_max_left ..)

private theorem cs :
    ∫ x, max (σ*x+a) 0 * max (τ*x+b) 0 ∂μ ≤ tail σ a * tail τ b := by
  have lp (s c : ℝ) : MemLp (fun x => max (s*x+c) 0) (ENNReal.ofReal 2) μ := by
    simpa using hinge_mem s c

  simpa [tail,Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => le_max_right ..)
      (Filter.Eventually.of_forall fun _ => le_max_right ..) (lp σ a) (lp τ b)

theorem owe_le_tail : owe σ a ≤ tail σ a := by simpa [owe,tail_zero] using cs σ a 0 1

theorem hinge_integrable : Integrable (fun x => max (σ*x+a) 0) μ :=
  (hinge_mem σ a).integrable (by norm_num)

theorem owe_add : owe (σ+τ) (a+b) ≤ owe σ a + owe τ b := by
  unfold owe
  rw [← integral_add (hinge_integrable ..) (hinge_integrable ..)]
  exact integral_mono (hinge_integrable ..)
    ((hinge_integrable ..).add (hinge_integrable ..)) (hinge_add σ a τ b)

theorem tail_add : tail (σ+τ) (a+b) ≤ tail σ a + tail τ b := by
  let z x := max ((σ+τ)*x+(a+b)) 0
  rcases (tail_nonneg (σ+τ) (a+b)).eq_or_lt with e | p
  · rw [← e]; exact add_nonneg (tail_nonneg ..) (tail_nonneg ..)
  apply le_of_mul_le_mul_left _ p
  rw [← sq, tail_sq, mul_add]
  apply le_trans _ (add_le_add (cs ..) (cs ..))
  have i (s c : ℝ) : Integrable (fun x => z x * max (s*x+c) 0) μ :=
    (hinge_mem ..).integrable_mul (hinge_mem ..)
  rw [← integral_add (i ..) (i ..)]
  refine integral_mono (hinge_mem ..).integrable_sq ((i ..).add (i ..)) ?_
  intro x
  dsimp [z]
  rw [sq, ← mul_add]
  gcongr

  exact hinge_add ..

theorem tail_le : tail σ a ≤ |σ| + |a| := by
  have e : tail σ 0 ≤ |σ| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [tail_sq, sq_abs]
    have m : ∫ x, x^2 ∂μ = 1 := by
      have h := variance_fun_id_gaussianReal («μ»:=0) (v:=1)
      rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
      simpa using h
    conv_rhs => rw [← mul_one (σ^2), ← m, ← integral_const_mul]
    refine integral_mono (hinge_mem ..).integrable_sq (x_mem.integrable_sq.const_mul _) ?_
    intro x
    dsimp
    rw [add_zero, ← mul_pow]
    cases max_choice (σ*x) 0 <;> simp [*,sq_nonneg]
  apply le_trans _ (add_le_add e (max_le (le_abs_self _) (abs_nonneg _)))
  rw [← tail_zero]
  simpa using tail_add σ 0 0 a


theorem owe_le : owe σ a ≤ |σ| + |a| := (owe_le_tail ..).trans (tail_le ..)

theorem tail_lip : |tail σ a - tail τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using tail_add (σ-τ) (a-b) τ b)).trans (tail_le ..)
  · rw [abs_sub_comm σ, abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using tail_add (τ-σ) (b-a) σ a)).trans (tail_le ..)

theorem tail_mono {a b : ℝ} (h : a ≤ b) : tail σ a ≤ tail σ b := by
  simpa [tail_zero,h] using tail_add 0 (a-b) σ b

theorem owe_lip : |owe σ a - owe τ b| ≤ |σ-τ| + |a-b| := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (by simpa using owe_add (σ-τ) (a-b) τ b)).trans (owe_le ..)
  · rw [abs_sub_comm σ, abs_sub_comm a]
    exact (sub_le_iff_le_add.mpr (by simpa using owe_add (τ-σ) (b-a) σ a)).trans (owe_le ..)

theorem owe_mono {a b : ℝ} (h : a ≤ b) : owe σ a ≤ owe σ b := by
  simpa [owe_zero,h] using owe_add 0 (a-b) σ b

private theorem scale {t : ℝ} (p : 0 ≤ t) (x : ℝ) :
    max (t*σ*x+t*a) 0 = t * max (σ*x+a) 0 := by
  rw [mul_max_of_nonneg _ _ p, mul_zero, mul_add, mul_assoc]

theorem owe_scale {t : ℝ} (p : 0 ≤ t) : owe (t*σ) (t*a) = t * owe σ a := by
  simp_rw [owe, scale _ _ p]
  exact integral_const_mul _ _

theorem tail_scale {t : ℝ} (p : 0 ≤ t) : tail (t*σ) (t*a) = t * tail σ a := by
  apply (sq_eq_sq₀ (tail_nonneg ..) (mul_nonneg p (tail_nonneg ..))).mp
  rw [tail_sq,mul_pow,tail_sq]
  simp_rw [scale _ _ p,mul_pow]
  exact integral_const_mul _ _


theorem tail_exp : tail σ a ≤ Real.exp (a + σ^2) := by
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [tail_sq]
  calc
    _ ≤ ∫ x, Real.exp (2*a) * Real.exp (2*σ*x) ∂μ := by
      apply integral_mono (hinge_mem ..).integrable_sq
        ((integrable_exp_mul_gaussianReal _).const_mul _)
      intro x
      dsimp
      rw [← Real.exp_add, show 2*a+2*σ*x=2*(σ*x+a) by ring,  two_mul (σ*x+a), Real.exp_add, ← sq]
      gcongr
      exact max_le (by linarith [Real.add_one_le_exp (σ*x+a)]) (Real.exp_nonneg _)
    _ = Real.exp (a + σ^2) ^ 2 := by
      rw [integral_const_mul]
      change Real.exp _ * mgf id μ _ = _
      rw [mgf_id_gaussianReal, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast; ring

end OAI.NumberTheory.RankCircuits.Normal
