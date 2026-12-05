module
public import OAI.Yamabe.Sobolev.Modes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI

public section
noncomputable section
namespace Yamabe.Sobolev

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s t : ℝ}

namespace Modes

def reflFreq : Modes ι E s ≃ₗᵢ[ℝ] Modes ι E s :=
  let op (a : Modes ι E s) : Modes ι E s := ⟨(fun n => a.coef (-n)), by
      have h : Summable _ := a.mem
      unfold WeightedSquareSummable
      simpa [Function.comp_def] using (Equiv.neg _).summable_iff.mpr h⟩
  { toFun := op
    invFun := op
    left_inv a := Modes.ext <| funext <| fun n => congrArg a.coef (neg_neg n)
    right_inv a := Modes.ext <| funext <| fun n => congrArg a.coef (neg_neg n)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    norm_map' a := by
      change ‖op a‖ = ‖a‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq, norm_sq]
      simpa [op] using (Equiv.neg _).tsum_eq (fun n => (frequencyWeight s n * ‖a.coef n‖)^2) }

@[simp] lemma coef_reflFreq (a : Modes ι E s) :
    (reflFreq a).coef = fun n => a.coef (-n) := by rfl

private lemma byScalar_point (f : (ι → ℤ) → ℝ) {C : ℝ}
    (h : ∀ n, frequencyWeight t n * |f n| ≤ C * frequencyWeight s n) (a : Modes ι E s) (n : ι → ℤ) :
    frequencyWeight t n * ‖f n • a.coef n‖ ≤ C * (frequencyWeight s n * ‖a.coef n‖) := by
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

def byScalar (f : (ι → ℤ) → ℝ)
    (h : ∃ C : ℝ, ∀ n, frequencyWeight t n * |f n| ≤ C * frequencyWeight s n) :
    Modes ι E s →L[ℝ] Modes ι E t :=
  LinearMap.mkContinuous
    ⟨⟨fun a => ⟨_, a.mem.of_le h.choose (byScalar_point f h.choose_spec a)⟩,
      fun _ _ => Modes.ext <| funext <| fun _ => smul_add _ _ _⟩,
      fun _ _ => Modes.ext <| funext <| fun _ => smul_comm _ _ _⟩
    h.choose
    (fun a => norm_le_of_weighted_coef_le a _
      (by simpa using (mul_nonneg (frequencyWeight_pos _ _).le (abs_nonneg _)).trans (h.choose_spec 0))
      (byScalar_point f h.choose_spec a))

@[simp] lemma coef_byScalar (f : (ι → ℤ) → ℝ)
    (h : ∃ C : ℝ, ∀ n, frequencyWeight t n * |f n| ≤ C * frequencyWeight s n) (a : Modes ι E s) :
    (byScalar f h a).coef = fun n => f n • a.coef n := by rfl

lemma norm_byScalar_le (f : (ι → ℤ) → ℝ) {C : ℝ}
    (h : ∀ n, frequencyWeight t n * |f n| ≤ C * frequencyWeight s n) :
    ‖byScalar (E:=E) f ⟨_, h⟩‖ ≤ C := by
  have hC : 0 ≤ C :=
    by simpa using (mul_nonneg (frequencyWeight_pos _ _).le (abs_nonneg _)).trans (h 0)
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun a =>
    norm_le_of_weighted_coef_le a _ hC (byScalar_point f h a)

open scoped Real

private lemma derivative_bound (h : t + 1 ≤ s) (n : ι → ℤ) (i : ι) :
    frequencyWeight t n * |-(2 * π * (n i : ℝ))| ≤ 2 * π * frequencyWeight s n := by
  have hp : 0 ≤ 2 * π := by positivity
  rw [abs_neg, abs_mul, abs_of_nonneg hp, ← Int.norm_eq_abs, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((?_ : _ ≤ frequencyWeight (t+1) n).trans (frequencyWeight_mono h n)) hp
  rw [frequencyWeight_add, frequencyWeight_one]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm n i).trans (le_add_of_nonneg_left zero_le_one))
    (frequencyWeight_pos _ _).le

def derivative (h : t + 1 ≤ s) (i : ι) : Modes ι E s →L[ℝ] Modes ι E t :=
  (byScalar _ ⟨2 * π, fun n => derivative_bound h n i⟩).comp
    reflFreq.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] lemma coef_derivative (h : t + 1 ≤ s) (i : ι) (a : Modes ι E s) (n : ι → ℤ) :
    (derivative h i a).coef n = -(2 * π * (n i : ℝ)) • a.coef (-n) := by rfl

lemma norm_derivative_le (h : t + 1 ≤ s) (i : ι) : ‖derivative (E:=E) h i‖ ≤ 2 * π :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => by
    rw [← reflFreq.norm_map a]
    exact (ContinuousLinearMap.le_opNorm _ (reflFreq a)).trans
      (mul_le_mul_of_nonneg_right (norm_byScalar_le _ (fun n => derivative_bound h n i)) (norm_nonneg _))

private def denom (n : ι → ℤ) : ℝ := 1 + ∑ i, 2 * π * ‖n i‖

private lemma denom_pos (n : ι → ℤ) : 0 < denom n :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _))

private lemma denom_le (n : ι → ℤ) : 1 + ‖n‖ ≤ denom n := by
  unfold denom
  refine add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (norm_nonneg _))).mpr ?_)
  intro i
  have hp : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  exact (le_mul_of_one_le_left (norm_nonneg _) hp).trans
    (Finset.single_le_sum (f := fun j => 2 * π * ‖n j‖) (fun _ _ => by positivity) (Finset.mem_univ i))

private def divide (h : s ≤ t + 1) : Modes ι E t →L[ℝ] Modes ι E s :=
  byScalar (fun n => (denom n)⁻¹) ⟨1, fun n => by
    rw [one_mul, abs_of_pos (inv_pos.mpr (denom_pos _)), ← div_eq_mul_inv]
    refine (div_le_iff₀ (denom_pos _)).mpr ((frequencyWeight_mono h n).trans ?_)
    rw [frequencyWeight_add, frequencyWeight_one]
    exact mul_le_mul_of_nonneg_left (denom_le _) (frequencyWeight_pos _ _).le⟩

private def sign (i : ι) : Modes ι E t →L[ℝ] Modes ι E t :=
  byScalar (fun n => if n i < 0 then -1 else 1)
    ⟨1, fun n => by by_cases h : n i < 0 <;> simp [h]⟩

private def flip (i : ι) : Modes ι E t →L[ℝ] Modes ι E t :=
  (sign i).comp reflFreq.toContinuousLinearEquiv.toContinuousLinearMap

def ungraph (h : s ≤ t + 1) : Modes ι E t × (ι → Modes ι E t) →L[ℝ] Modes ι E s :=
  (divide h).comp
    (ContinuousLinearMap.fst ℝ _ _ +
      (∑ i, (flip i).comp (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.snd ℝ _ _))

lemma coef_ungraph (h : s ≤ t + 1) (a : Modes ι E t) (b : ι → Modes ι E t)
    (hb : ∀ i n, (b i).coef n = -(2 * π * (n i : ℝ)) • a.coef (-n)) :
    (ungraph h (a,b)).coef = a.coef := by
  funext n
  have hf (i : ι) : (flip i (b i)).coef n = (2 * π * ‖n i‖) • a.coef n := by
    change (if n i < 0 then -1 else 1 : ℝ) • (b i).coef (-n) = _
    rw [hb, Pi.neg_apply, neg_neg, Int.cast_neg, mul_neg, neg_neg, smul_smul,
      Int.norm_eq_abs]
    by_cases hi : n i < 0
    · rw [ite_eq_left hi, abs_of_neg (by exact_mod_cast hi), neg_one_mul, mul_neg]
    · rw [ite_eq_right hi, abs_of_nonneg (by exact_mod_cast not_lt.mp hi), one_mul]
  have hd (c : Modes ι E t) : (divide h c).coef n = (denom n)⁻¹ • c.coef n := by rfl
  simp only [ungraph, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    sum_apply, ContinuousLinearMap.proj_apply,
    hd, coef_add, coef_sum, Pi.add_apply, Finset.sum_apply, hf, ← Finset.sum_smul]
  simpa only [denom, add_smul, one_smul] using inv_smul_smul₀ (denom_pos n).ne' (a.coef n)

def graph (h : t + 1 ≤ s) : Modes ι E s →L[ℝ] Modes ι E t × (ι → Modes ι E t) :=
  (lower ((le_add_of_nonneg_right zero_le_one).trans h)).prod
    (ContinuousLinearMap.pi (fun i => derivative h i))

lemma graph_apply (h : t + 1 ≤ s) (a : Modes ι E s) :
    graph h a = (lower ((le_add_of_nonneg_right zero_le_one).trans h) a,
      fun i => derivative h i a) := by rfl

@[simp] lemma ungraph_graph (h : s ≤ t + 1) (h' : t + 1 ≤ s) (a : Modes ι E s) :
    ungraph h (graph h' a) = a := by
  rw [graph_apply]
  ext
  rw [coef_ungraph, coef_lower]
  intro i n
  rw [coef_derivative, coef_lower]

end Modes

end Yamabe.Sobolev

end

end

end OAI
