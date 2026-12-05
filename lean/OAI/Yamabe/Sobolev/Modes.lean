module
public import OAI.Analysis.Hilbert.Hilbertizable
public import OAI.Yamabe.Sobolev.WeightedModes

namespace OAI

public section
noncomputable section
namespace Yamabe.Sobolev

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {s t : ℝ}

namespace Modes

lemma norm_le_of_weighted_coef_le (a : Modes ι E s) (b : Modes ι F t) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, frequencyWeight t n * ‖b.coef n‖ ≤ C * (frequencyWeight s n * ‖a.coef n‖)) : ‖b‖ ≤ C * ‖a‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) b.mem (Summable.mul_left _ a.mem)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (frequencyWeight_pos _ _).le (norm_nonneg _)) (h n) _

lemma norm_le_of_coef_le (a : Modes ι E s) (b : Modes ι F s) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖b.coef n‖ ≤ C * ‖a.coef n‖) : ‖b‖ ≤ C * ‖a‖ :=
  norm_le_of_weighted_coef_le a b hC fun n => by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h n) (frequencyWeight_pos _ _).le

private lemma lower_norm_le (h : t ≤ s) (a : Modes ι E s) (b : Modes ι E t)
    (he : b.coef = a.coef) : ‖b‖ ≤ 1 * ‖a‖ :=
  norm_le_of_weighted_coef_le a b zero_le_one fun n => by
    rw [one_mul, he]
    exact mul_le_mul_of_nonneg_right (frequencyWeight_mono h n) (norm_nonneg _)

def lower (h : t ≤ s) : Modes ι E s →L[ℝ] Modes ι E t :=
  LinearMap.mkContinuous ⟨⟨fun a => ⟨a.coef, a.mem.mono h⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    1 (fun a => lower_norm_le h a _ rfl)

@[simp] lemma coef_lower (h : t ≤ s) (a : Modes ι E s) : (lower h a).coef = a.coef := by rfl

lemma norm_lower_le (h : t ≤ s) (a : Modes ι E s) : ‖lower h a‖ ≤ ‖a‖ := by
  simpa using lower_norm_le h a (lower h a) rfl

lemma lower_injective (h : t ≤ s) : Function.Injective (lower (ι:=ι) (E:=E) h) :=
  fun _ _ he => coef_injective (by simpa only [coef_lower] using congrArg coef he)

def map (f : E →L[ℝ] F) : Modes ι E s →L[ℝ] Modes ι F s :=
  LinearMap.mkContinuous
    ⟨⟨fun a => ⟨_, a.mem.map f⟩, fun _ _ => Modes.ext (funext (fun _ => map_add f _ _))⟩,
     fun _ _ => Modes.ext (funext (fun _ => map_smul f _ _))⟩
    ‖f‖ (fun a => norm_le_of_coef_le a _ (norm_nonneg _) (fun _ => f.le_opNorm _))

@[simp] lemma coef_map (f : E →L[ℝ] F) (a : Modes ι E s) :
    (map f a).coef = fun n => f (a.coef n) := by rfl

lemma norm_map_le (f : E →L[ℝ] F) (a : Modes ι E s) : ‖map f a‖ ≤ ‖f‖ * ‖a‖ :=
  norm_le_of_coef_le a _ (norm_nonneg _) (fun _ => f.le_opNorm _)

def mapL : (E →L[ℝ] F) →L[ℝ] (Modes ι E s →L[ℝ] Modes ι F s) :=
  LinearMap.mkContinuous
    ⟨⟨map, fun _ _ => ContinuousLinearMap.ext (fun _ => Modes.ext rfl)⟩,
      fun _ _ => ContinuousLinearMap.ext (fun _ => Modes.ext rfl)⟩
    1 (fun f => by rw [one_mul]; exact (map f).opNorm_le_bound (norm_nonneg _) (norm_map_le f))

@[simp] lemma mapL_apply (f : E →L[ℝ] F) : mapL (ι:=ι) (s:=s) f = map f := by rfl

def mapEquiv (e : E ≃L[ℝ] F) : Modes ι E s ≃L[ℝ] Modes ι F s where
  __ := (map e.toContinuousLinearMap).toLinearMap
  invFun := map e.symm.toContinuousLinearMap
  left_inv _ := Modes.ext (funext (fun _ => e.left_inv _))
  right_inv _ := Modes.ext (funext (fun _ => e.right_inv _))
  continuous_toFun := (map _).continuous
  continuous_invFun := (map _).continuous

@[simp] lemma mapEquiv_apply (e : E ≃L[ℝ] F) (a : Modes ι E s) :
    mapEquiv e a = map e.toContinuousLinearMap a := by rfl

@[simp] lemma mapEquiv_symm (e : E ≃L[ℝ] F) :
    (mapEquiv (ι:=ι) (s:=s) e).symm = mapEquiv e.symm := by rfl

def single (n : ι → ℤ) : E →L[ℝ] Modes ι E s := by
  classical
  exact weighted.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.singleContinuousLinearMap ℝ (fun _ => E) 2 n).comp
      (frequencyWeight s n • ContinuousLinearMap.id ℝ E))

open Classical in
private lemma weighted_single (n : ι → ℤ) (x : E) :
    weighted (single (s:=s) n x) = lp.single 2 n (frequencyWeight s n • x) :=
  weighted.apply_symm_apply _

@[simp] lemma coef_single_self (n : ι → ℤ) (x : E) :
    (single (s:=s) n x).coef n = x := by
  classical
  apply smul_right_injective _ (frequencyWeight_pos s n).ne'
  dsimp only
  rw [← weighted_apply, weighted_single, lp.single_apply_self]

@[simp] lemma coef_single_of_ne {n k : ι → ℤ} (h : k ≠ n) (x : E) :
    (single (s:=s) n x).coef k = 0 := by
  classical
  apply smul_right_injective _ (frequencyWeight_pos s k).ne'
  dsimp only
  rw [← weighted_apply, weighted_single, lp.single_apply, Pi.single_eq_of_ne h, smul_zero]

@[simp] lemma norm_single (n : ι → ℤ) (x : E) : ‖single (s:=s) n x‖ = frequencyWeight s n * ‖x‖ := by
  classical
  rw [← weighted.norm_map, weighted_single, lp.norm_single (by norm_num), norm_smul,
    Real.norm_of_nonneg (frequencyWeight_pos _ _).le]

lemma hasSum_single (a : Modes ι E s) : HasSum (fun n => single n (a.coef n)) a := by
  classical
  have he (n : ι → ℤ) :
      weighted.symm (lp.single 2 n (weighted a n)) = single (s:=s) n (a.coef n) := by
    apply weighted.injective
    rw [weighted_single, weighted.apply_symm_apply, weighted_apply]
  simpa only [Function.comp_def, he, weighted.symm_apply_apply] using
    (lp.hasSum_single (by norm_num) (weighted a)).map (weighted (s:=s)).symm (weighted (s:=s)).symm.continuous

private lemma summable_inv_sq (hs : (Fintype.card ι : ℝ) / 2 < s) :
    Summable (fun n : ι → ℤ => (frequencyWeight (-s) n)^2) := by
  simp_rw [pow_two, ← frequencyWeight_add]
  exact summable_frequencyWeight (by linarith)

lemma sum_norm_coef_le (a : Modes ι E s) (hs : (Fintype.card ι : ℝ) / 2 < s)
    (u : Finset (ι → ℤ)) :
    (∑ n ∈ u, ‖a.coef n‖) ≤ Real.sqrt (∑' n : ι → ℤ, (frequencyWeight (-s) n)^2) * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq u (frequencyWeight (-s)) (fun n => frequencyWeight s n * ‖a.coef n‖)
  simp_rw [← mul_assoc, ← frequencyWeight_add, neg_add_cancel, frequencyWeight_zero, one_mul] at h
  exact h.trans (mul_le_mul
    ((summable_inv_sq hs).sum_le_tsum _ (fun _ _ => sq_nonneg _))
    ((show Summable _ from a.mem).sum_le_tsum _ (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (tsum_nonneg (fun _ => sq_nonneg _)))

lemma summable_norm_coef (a : Modes ι E s) (hs : (Fintype.card ι : ℝ) / 2 < s) :
    Summable (fun n => ‖a.coef n‖) :=
  summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_coef_le a hs)

lemma tsum_norm_coef_le (a : Modes ι E s) (hs : (Fintype.card ι : ℝ) / 2 < s) :
    (∑' n, ‖a.coef n‖) ≤ Real.sqrt (∑' n : ι → ℤ, (frequencyWeight (-s) n)^2) * ‖a‖ :=
  le_of_tendsto' (summable_norm_coef a hs).hasSum (sum_norm_coef_le a hs)

lemma summable_coef [CompleteSpace E] (a : Modes ι E s)
    (hs : (Fintype.card ι : ℝ) / 2 < s) : Summable a.coef :=
  (summable_norm_coef a hs).of_norm

open Analysis.Hilbert
instance [Hilbertizable E] : Hilbertizable (Modes ι E s) := by
  obtain ⟨H, _c, _i, ⟨e⟩⟩ := Hilbertizable.exists_equiv E
  exact Hilbertizable.ofEquiv (mapEquiv e)
end Modes

end Yamabe.Sobolev

end

end

end OAI
