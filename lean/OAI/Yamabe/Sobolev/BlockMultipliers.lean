module

public import OAI.Yamabe.Sobolev.CoefficientPair
public import OAI.Yamabe.Sobolev.CompactEmbedding
public import OAI.Yamabe.Sobolev.Multiplier

namespace OAI

/-!
# ± block multipliers on Hartley Fourier coefficients

Block at frequency `n` stores Hartley coefficients at `(n, -n)`, with redundancy: the
block at `-n` is the swap of the block at `n`.
-/

public noncomputable section

namespace Yamabe.Sobolev.Modes

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {s t : ℝ}

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def block (n : ι → ℤ) : Modes ι E s →L[ℝ] CoefficientPair E :=
  CoefficientPair.lift (coefL n) (coefL (-n))

@[simp] lemma fst_block (n : ι → ℤ) (a : Modes ι E s) :
    (block n a).fst = a.coef n := by simp [block]

@[simp] lemma snd_block (n : ι → ℤ) (a : Modes ι E s) :
    (block n a).snd = a.coef (-n) := by simp [block]

lemma block_neg (n : ι → ℤ) (a : Modes ι E s) :
    block (-n) a = CoefficientPair.swap (block n a) := by
  apply CoefficientPair.ext <;> simp

lemma ext_block {a b : Modes ι E s} (h : ∀ n, block n a = block n b) : a = b := by
  ext n
  simpa only [fst_block] using congrArg WithLp.fst (h n)

lemma block_lower (n : ι → ℤ) (h : t ≤ s) (a : Modes ι E s) :
    block n (lower h a) = block n a := by
  apply CoefficientPair.ext <;> simp

lemma block_map (n : ι → ℤ) (A : E →L[ℝ] F) (a : Modes ι E s) :
    block n (map A a) = CoefficientPair.map A (block n a) := by
  apply CoefficientPair.ext <;> simp

lemma block_derivative (n : ι → ℤ) (h : t + 1 ≤ s) (i : ι) (a : Modes ι E s) :
    block n (derivative h i a) = (2 * Real.pi * (n i : ℝ)) • CoefficientPair.J (block n a) := by
  apply CoefficientPair.ext <;> simp

lemma hasSum_sq_block (a : Modes ι E s) :
    HasSum (fun n => (frequencyWeight s n * ‖block n a‖)^2) (2 * ‖a‖^2) := by
  have h : HasSum (fun n => (frequencyWeight s n * ‖a.coef n‖)^2) (‖a‖^2) := by
    rw [norm_sq]
    exact Summable.hasSum a.mem
  simpa [Function.comp_def, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add, two_mul] using
    h.add ((Equiv.neg _).hasSum_iff.mpr h)

end

section
variable [InnerProductSpace ℝ E]

lemma hasSum_inner_block (a b : Modes ι E s) :
    HasSum (fun n => frequencyWeight s n ^ 2 * inner ℝ (block n a) (block n b))
      (2 * inner ℝ a b) := by
  have h : HasSum (fun n => frequencyWeight s n ^ 2 * inner ℝ (a.coef n) (b.coef n)) (inner ℝ a b) := by
    simpa only [weighted_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, LinearIsometryEquiv.inner_map_map] using
      lp.hasSum_inner (𝕜 := ℝ) (weighted a) (weighted b)
  simpa [Function.comp_def, mul_add, two_mul] using
    h.add ((Equiv.neg _).hasSum_iff.mpr h)

end

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

private def pack : Modes ι E s →L[ℝ] Modes ι (CoefficientPair E) s :=
  map (CoefficientPair.lift (ContinuousLinearMap.id ..) 0) +
  map (CoefficientPair.lift 0 (ContinuousLinearMap.id ..)) ∘L
    reflFreq.toContinuousLinearEquiv.toContinuousLinearMap

private lemma coef_pack (a : Modes ι E s) (n : ι → ℤ) : (pack a).coef n = block n a := by
  apply CoefficientPair.ext <;> simp [pack]

lemma norm_le_of_block_le (a : Modes ι E s) (b : Modes ι F t) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖block n b‖ ≤ C * frequencyWeight (s - t) n * ‖block n a‖) :
    ‖b‖ ≤ C * ‖a‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_pow, mul_left_comm _ (C ^ 2)]
  refine hasSum_le (fun n => ?_) b.hasSum_sq_block (a.hasSum_sq_block.mul_left (C ^ 2))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (frequencyWeight_pos _ _).le (norm_nonneg _))
  rw [mul_comm (frequencyWeight s n), ← mul_assoc, ← le_frequencyWeight_sub_iff, mul_right_comm C]
  exact h n

variable (σ : (ι → ℤ) → CoefficientPair E →L[ℝ] CoefficientPair F)

/-- ± symmetric symbol, bounded with respect to order `d`. -/
@[expose] def symbolOK (d : ℝ) : Prop :=
  (∀ n v, σ (-n) (CoefficientPair.swap v) = CoefficientPair.swap (σ n v)) ∧
  ∃ C : ℝ, ∀ n, ‖σ n‖ ≤ C * frequencyWeight d n

def mult (h : symbolOK σ (s - t)) : Modes ι E s →L[ℝ] Modes ι F t :=
  map (WithLp.fstL 2 ℝ F F) ∘L diag σ h.2 ∘L pack

lemma coef_mult (h : symbolOK σ (s - t)) (a : Modes ι E s) (n : ι → ℤ) :
    (mult σ h a).coef n = (σ n (block n a)).fst := by
  simp [mult, coef_pack]

@[simp] lemma block_mult (h : symbolOK σ (s - t)) (n : ι → ℤ) (a : Modes ι E s) :
    block n (mult σ h a) = σ n (block n a) := by
  apply CoefficientPair.ext <;> simp [coef_mult, block_neg, h.1]

lemma norm_mult_le (h : symbolOK σ (s - t)) {C : ℝ}
    (hb : ∀ n, ‖σ n‖ ≤ C * frequencyWeight (s - t) n) :
    ‖mult σ h‖ ≤ C := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro a
  apply norm_le_of_block_le _ _ hC
  intro n
  rw [block_mult]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))

variable {σ} in
lemma symbolOK.mono (h : symbolOK σ s) (hle : s ≤ t) : symbolOK σ t := by
  obtain ⟨hs, C, hb⟩ := h
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  exact ⟨hs, C, fun n => (hb n).trans (mul_le_mul_of_nonneg_left (frequencyWeight_mono hle n) hC)⟩

lemma isCompactOperator_mult [FiniteDimensional ℝ F] {d : ℝ}
    (h : symbolOK σ d) (hd : d < s - t) :
    IsCompactOperator (mult (s := s) (t := t) σ (h.mono hd.le)) := by
  have hr : t < s - d := lt_sub_comm.mp hd
  have hu : symbolOK σ (s - (s - d)) := by simpa using h
  have he : mult (s := s) (t := t) σ (h.mono hd.le) =
      (lower hr.le).comp (mult σ hu) := by
    refine ContinuousLinearMap.ext fun _ => ext_block fun _ => ?_
    rw [ContinuousLinearMap.comp_apply, block_lower, block_mult, block_mult]
  rw [he]
  exact (isCompactOperator_lower hr).comp_clm _

end Yamabe.Sobolev.Modes

end

end OAI
