module

public import OAI.NumberTheory.Langlands.LProfile
public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg
import OAI.MeasureTheory.Langlands.IntegralMem

/-!
# Matrix mixed degree of a profile
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LProfile

open MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup Filter Topology
open scoped NNReal Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (P Q : LProfile G)

section Signal

/-- Weight by `exp(x/2)`. -/
def signal (z : TimeGroup G) : ℝ := √(scale z) * P z

theorem signal_nonneg (z : TimeGroup G) : 0 ≤ P.signal z :=
  mul_nonneg (Real.sqrt_nonneg _) (P.nonneg _)

theorem measurable_signal : Measurable P.signal :=
  continuous_scale.sqrt.measurable.mul P.measurable

theorem integrable_signal : Integrable P.signal (kappa G) :=
  (P.integrable.add P.integrable_weight).mono_nonneg P.measurable_signal.aestronglyMeasurable
    (.of_forall P.signal_nonneg) (.of_forall fun z => by
      change √(scale z) * P z ≤ P z + scale z * P z
      nth_rw 2 [← one_mul (P z)]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (scale_pos z).le]) (P.nonneg _))

@[simp] theorem signal_zero : (0 : LProfile G).signal = 0 := by ext; simp [signal]

theorem signal_add : (P + Q).signal = P.signal + Q.signal := by ext; simp [signal, mul_add]

theorem signal_smul (r : ℝ≥0) : (r • P).signal = (r : ℝ) • P.signal := by
  ext; simp [signal, mul_left_comm]

theorem signal_right (z x) : (P.right z).signal x = √(scale z) * P.signal (x * z⁻¹) := by
  unfold signal
  rw [right_apply, ← mul_assoc, ← Real.sqrt_mul (scale_pos z).le,
    mul_comm (scale z), ← scale_mul, inv_mul_cancel_right]

theorem signal_rev (x) : P.rev.signal x = P.signal x⁻¹ := by
  change √(scale x) * (scale x⁻¹ * P x⁻¹) = √(scale x⁻¹) * P x⁻¹
  rw [← mul_assoc, scale_inv, Real.sqrt_inv]
  congr 1
  rw [← div_eq_mul_inv, div_eq_iff (scale_pos _).ne', ← div_eq_inv_mul,
    eq_div_iff (Real.sqrt_pos.2 (scale_pos _)).ne', Real.mul_self_sqrt (scale_pos _).le]

theorem signal_trunc (T : ℝ) :
    (P.trunc T).signal.toFun = {z | |z.1.toAdd| < T}.indicator P.signal := by
  ext
  rw [Profile.signal_apply, trunc_coe, Set.indicator_apply, Set.indicator_apply]
  split <;> simp [signal, scale, Real.exp_half]

end Signal

variable (p : TimeMode G)

/-- Matrix mixed degree, with profiles at Haar mass rather than probabilities. -/
def coord : p.Mat := ∫ z, P z • p.S z ∂kappa G

theorem coord_mem : P.coord p ∈ p.alg :=
  integral_mem_submodule p.alg.toSubmodule.closed_of_finiteDimensional
    (.of_forall fun z => p.alg.smul_mem (p.S_mem_alg z) _)

theorem integrable_smul_S : Integrable (fun z => P z • p.S z) (kappa G) := by
  refine (P.integrable_signal.mul_const (√(p.dim : ℝ))).mono'
    (P.measurable.aestronglyMeasurable.smul p.continuous_S.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_smul, p.norm_S, Real.norm_of_nonneg (P.nonneg _), signal, mul_comm _ (P z),
    mul_assoc]

theorem coord_eq_signal : P.coord p = ∫ z, P.signal z • p.ρ z ∂kappa G := by
  simp only [coord, p.S_apply, signal, smul_smul]
  simp [mul_comm]

@[simp] theorem coord_zero : (0 : LProfile G).coord p = 0 := by simp [coord]

@[simp] theorem coord_add : (P + Q).coord p = P.coord p + Q.coord p := by
  simp only [coord, add_apply, add_smul]
  exact integral_add (P.integrable_smul_S p) (Q.integrable_smul_S p)

@[simp] theorem coord_smul (r : ℝ≥0) : (r • P).coord p = (r : ℝ) • P.coord p := by
  simp only [coord, smul_apply, mul_smul, integral_smul]

@[simp] theorem coord_sum {ι : Type*} (f : ι → LProfile G) (s : Finset ι) :
    (∑ i ∈ s, f i).coord p = ∑ i ∈ s, (f i).coord p :=
  map_sum (AddMonoidHom.mk' (fun P : LProfile G => P.coord p) (fun _ _ => coord_add ..)) f s

@[simp] theorem coord_right (z) : (P.right z).coord p = P.coord p * p.S z := by
  unfold coord
  rw [← integral_mul_right_eq_self _ z]
  simp only [right_apply, mul_inv_cancel_right, map_mul, ← smul_mul_assoc]
  exact ((ContinuousLinearMap.mul ℝ p.Mat).flip (p.S z)).integral_comp_comm
    (P.integrable_smul_S p)

@[simp] theorem coord_rev : P.rev.coord p = star (P.coord p) := by
  unfold coord
  rw [← integral_inv_eq_self]
  refine Eq.trans ?_ ((starL' ℝ).toContinuousLinearMap.integral_comp_comm
    (P.integrable_smul_S p))
  apply integral_congr_ae
  filter_upwards with z
  change (scale z⁻¹⁻¹ * P z⁻¹⁻¹) • p.S z⁻¹ = star (P z • p.S z)
  rw [inv_inv, star_smul, star_trivial, p.star_S, smul_smul, mul_comm]

end OAI.NumberTheory.Langlands.LProfile
