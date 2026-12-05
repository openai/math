module

public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

namespace MetricCoefficients

variable {d : MetricCoefficients} {A B : Mat}

theorem pack_matrix (U : Mat) (v : ℝ) : (pack U v).matrix = U := rfl

theorem ext_matrix {d e : MetricCoefficients} (hm : d.matrix = e.matrix) (hs : d.2 = e.2) : d = e :=
  Prod.ext (congrArg (fun m : Mat => fun i j => m i j) hm) hs

theorem IsPositive.posDef (h : d.IsPositive) : d.matrix.PosDef := h

theorem IsPositive.transpose (h : d.IsPositive) : d.matrixᵀ = d.matrix :=
  (Matrix.conjTranspose_eq_transpose_of_trivial d.matrix).symm.trans h.posDef.isHermitian

theorem IsPositive.swap (h : d.IsPositive) (i j : Fin 2) : d.matrix i j = d.matrix j i :=
  congrArg (fun m : Mat => m j i) h.transpose

theorem IsPositive.diag_pos (h : d.IsPositive) (i : Fin 2) : 0 < d.matrix i i :=
  h.posDef.diag_pos

theorem IsPositive.momentumNormSq_pos (h : d.IsPositive) {x : Vec} (hx : x ≠ 0) :
    0 < d.momentumNormSq x := by
  simpa [momentumNormSq] using h.posDef.dotProduct_mulVec_pos hx

theorem IsPositive.momentumNormSq_nonneg (h : d.IsPositive) (x : Vec) : 0 ≤ d.momentumNormSq x := by
  simpa [momentumNormSq] using h.posDef.posSemidef.dotProduct_mulVec_nonneg x

private theorem factor_momentumNormSq (hs : d.matrix 0 1 = d.matrix 1 0) (x : Vec) :
    d.matrix 0 0 * d.momentumNormSq x =
      (d.matrix 0 0 * x 0 + d.matrix 0 1 * x 1)^2 + d.matrix.det * (x 1)^2 := by
  simp [momentumNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, hs]
  ring

theorem IsPositive.det_pos (h : d.IsPositive) : 0 < d.matrix.det := by
  let x : Vec := ![-d.matrix 0 1, d.matrix 0 0]
  have hn : x ≠ 0 := fun hx =>
    (h.diag_pos 0).ne (congrFun hx 1).symm
  have hp := mul_pos (h.diag_pos 0) (h.momentumNormSq_pos hn)
  rw [factor_momentumNormSq (h.swap 0 1)] at hp
  change 0 < (d.matrix 0 0 * -d.matrix 0 1 + d.matrix 0 1 * d.matrix 0 0)^2 + _ at hp
  rw [show d.matrix 0 0 * -d.matrix 0 1 + d.matrix 0 1 * d.matrix 0 0 = 0 by ring, zero_pow (by decide), zero_add] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

theorem good_iff :
    d.IsPositive ↔ d.matrix 0 1 = d.matrix 1 0 ∧ 0 < d.matrix 0 0 ∧ 0 < d.matrix.det := by
  refine ⟨fun h => ⟨h.swap 0 1, h.diag_pos 0, h.det_pos⟩, ?_⟩
  rintro ⟨hs, h0, hd⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hs.symm
    · exact hs
    · rfl
  · intro x hx
    rw [star_trivial]
    change 0 < d.momentumNormSq x
    apply pos_of_mul_pos_right _ h0.le
    rw [factor_momentumNormSq hs]
    by_cases h1 : x 1 = 0
    · have H : x 0 ≠ 0 := by
        intro h2
        apply hx
        funext i
        fin_cases i
        · exact h2
        · exact h1
      simpa [h1] using sq_pos_of_ne_zero (mul_ne_zero h0.ne' H)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h1))

theorem IsPositive.sq_angularNorm (h : d.IsPositive) (x : Vec) : d.angularNorm x ^ 2 = x ⬝ᵥ
    (d.matrix⁻¹ *ᵥ x) := by
  refine Real.sq_sqrt ?_
  simpa using h.posDef.inv.posSemidef.dotProduct_mulVec_nonneg x

theorem angularNorm_smul (d : MetricCoefficients) (t : ℝ) (x : Vec) : d.angularNorm
    (t • x) = |t| * d.angularNorm x := by
  unfold angularNorm
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem angularNorm_nonneg (d : MetricCoefficients) (x : Vec) : 0 ≤ d.angularNorm x :=
    Real.sqrt_nonneg _

theorem angularNorm_zero (d : MetricCoefficients) : d.angularNorm 0 = 0 := by simp [angularNorm]

theorem pull_matrix (d : MetricCoefficients) (A : Mat) :
    (d.pull A).matrix = Aᵀ * d.matrix * A := rfl

theorem pull_det (d : MetricCoefficients) (A : Mat) :
    (d.pull A).matrix.det = A.det ^ 2 * d.matrix.det := by
  rw [pull_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem pull_one (d : MetricCoefficients) : d.pull 1 = d := by
  apply ext_matrix
  · simp [pull_matrix]
  · simp [pull, pack]

theorem pull_pull (d : MetricCoefficients) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (d.pull A).pull B = d.pull (A * B) := by
  apply ext_matrix
  · simp only [pull_matrix, Matrix.transpose_mul, mul_assoc]
  · simp only [pull, pack, Matrix.det_mul, Real.log_mul hA hB, sub_sub]

theorem pull_momentumNormSq (d : MetricCoefficients) (A : Mat) (x : Vec) :
    (d.pull A).momentumNormSq x = d.momentumNormSq (A *ᵥ x) := by
  rw [momentumNormSq, pull_matrix, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

theorem pull_angularNorm (d : MetricCoefficients) (hA : A.det ≠ 0) (x : Vec) :
    (d.pull A).angularNorm (Aᵀ *ᵥ x) = d.angularNorm x := by
  have hs : A * (d.pull A).matrix⁻¹ * Aᵀ = d.matrix⁻¹ := by
    rw [pull_matrix, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc A,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mul, mul_assoc,
      Matrix.nonsing_inv_mul, mul_one]
    simpa using isUnit_iff_ne_zero.mpr hA
  unfold angularNorm
  rw [← hs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x A, Matrix.mulVec_transpose]

theorem pull_good_iff (hA : A.det ≠ 0) : (d.pull A).IsPositive ↔ d.IsPositive := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hA)
  rw [IsPositive, pull_matrix, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    Matrix.IsUnit.posDef_star_left_conjugate_iff hu]
  rfl

theorem IsPositive.pull (h : d.IsPositive) (hA : A.det ≠ 0) : (d.pull A).IsPositive :=
  (pull_good_iff hA).2 h

theorem IsPositive.pull_logWeight (h : d.IsPositive) (hA : A.det ≠ 0) :
    (d.pull A).logWeight = d.logWeight := by
  unfold logWeight
  rw [pull_det, Real.log_mul (pow_ne_zero _ hA) h.det_pos.ne', Real.log_pow]
  change d.2 - Real.log A.det + _ = _
  push_cast
  ring

theorem IsPositive.pull_weight (h : d.IsPositive) (hA : A.det ≠ 0) :
    (d.pull A).weight = d.weight :=
  congrArg Real.exp (h.pull_logWeight hA)

theorem weight_pos (d : MetricCoefficients) : 0 < d.weight := Real.exp_pos _

theorem IsPositive.weight_eq (h : d.IsPositive) :
    d.weight = Real.exp d.2 * Real.sqrt d.matrix.det := by
  rw [weight, logWeight, Real.exp_add, ← Real.log_sqrt h.det_pos.le, Real.exp_log (Real.sqrt_pos.mpr h.det_pos)]

end MetricCoefficients

end Yamabe.Surgery.ToricCorner

end
end
end OAI

namespace OAI

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open Filter Topology

section
variable {f g : Vec → MetricCoefficients} {A B : Mat} {x : Vec}

theorem pullCoord_one (f : Vec → MetricCoefficients) :
    pullCoord 1 f = f := by
  funext z
  simp [pullCoord, MetricCoefficients.pull_one]

theorem pullCoord_pullCoord (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    pullCoord B (pullCoord A f) = pullCoord (A * B) f := by
  funext z
  simp [pullCoord, MetricCoefficients.pull_pull _ hA hB]

theorem grad2_congr {f g : Vec → ℝ} (h : f =ᶠ[𝓝 x] g) :
    grad2 f x = grad2 g x := by
  unfold grad2
  rw [h.fderiv_eq]

theorem curlVec_congr (h : f =ᶠ[𝓝 x] g) :
    curlVec f x = curlVec g x := by
  funext i
  have hk (j : Fin 2) :
      (fun y => (f y).1 i j) =ᶠ[𝓝 x] fun y => (g y).1 i j :=
    h.mono (fun y hy => congrArg (fun d : MetricCoefficients => d.1 i j) hy)
  rw [curlVec, grad2_congr (hk _), grad2_congr (hk _)]
  rfl

theorem defectVec_congr (h : f =ᶠ[𝓝 x] g) :
    defectVec f x = defectVec g x := by
  have hk : (fun y => (f y).2) =ᶠ[𝓝 x] fun y => (g y).2 :=
    h.mono (fun y hy => congrArg Prod.snd hy)
  rw [defectVec, grad2_congr hk, h.eq_of_nhds]
  rfl

theorem P_congr (h : f =ᶠ[𝓝 x] g) :
    normalizedCurl f x = normalizedCurl g x := by
  rw [normalizedCurl, h.eq_of_nhds, curlVec_congr h]
  rfl

theorem defectNorm_congr (h : f =ᶠ[𝓝 x] g) :
    defectNorm f x = defectNorm g x := by
  rw [defectNorm, h.eq_of_nhds, defectVec_congr h]
  rfl

theorem logWeightGradientNorm_congr (h : f =ᶠ[𝓝 x] g) :
    logWeightGradientNorm f x = logWeightGradientNorm g x := by
  have hk : (fun y => (f y).logWeight) =ᶠ[𝓝 x] fun y => (g y).logWeight :=
    h.mono (fun y hy => congrArg MetricCoefficients.logWeight hy)
  rw [logWeightGradientNorm, h.eq_of_nhds, grad2_congr hk]
  rfl

def mulV (A : Mat) : Vec →L[ℝ] Vec :=
  ⟨A.mulVecLin, by
    change Continuous (fun x i => (A *ᵥ x) i)
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop⟩

theorem mulV_apply (A : Mat) (x : Vec) : mulV A x = A *ᵥ x := rfl

theorem fderiv_eq_dot_grad2 (u : Vec → ℝ) (x v : Vec) :
    fderiv ℝ u x v = v ⬝ᵥ grad2 u x := by
  conv_lhs =>
    arg 2
    equals v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 => funext i; fin_cases i <;> simp
  simp [dotProduct, Fin.sum_univ_two, grad2]

theorem grad2_mulV {u : Vec → ℝ} (hu : DifferentiableAt ℝ u (A *ᵥ x)) :
    grad2 (fun y => u (A *ᵥ y)) x = Aᵀ *ᵥ grad2 u (A *ᵥ x) := by
  funext i
  change fderiv ℝ (u ∘ Matrix.mulVec A) x (Pi.single i 1) = _
  rw [(hu.hasFDerivAt.comp x (mulV A).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_eq_dot_grad2, mulV_apply,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  simp

theorem defectVec_pull (hf : DifferentiableAt ℝ f (A *ᵥ x)) :
    defectVec (pullCoord A f) x = Aᵀ *ᵥ defectVec f (A *ᵥ x) := by
  have h : grad2 (fun y => (pullCoord A f y).2) x =
      grad2 (fun y => (f (A *ᵥ y)).2) x := by
    unfold grad2
    simp only [pullCoord, MetricCoefficients.pull, MetricCoefficients.pack, fderiv_sub_const]
  unfold defectVec
  rw [h, grad2_mulV hf.snd, Matrix.mulVec_sub]
  simp [pullCoord, MetricCoefficients.pull_matrix, mul_assoc]

theorem defectNorm_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ x)) :
    defectNorm (pullCoord A f) x = defectNorm f (A *ᵥ x) := by
  rw [defectNorm, defectVec_pull hf, pullCoord, MetricCoefficients.pull_angularNorm _ hA]
  rfl

private def pulledEntry (A : Mat) (i j : Fin 2) : MetricCoefficients →L[ℝ] ℝ where
  toFun d := (Aᵀ * d.matrix * A) i j
  map_add' d e := by
    rw [show (d+e).matrix = d.matrix + e.matrix from rfl, mul_add, add_mul]
    rfl
  map_smul' k d := by
    rw [show (k • d).matrix = k • d.matrix from rfl, mul_smul_comm, smul_mul_assoc]
    rfl
  cont := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, MetricCoefficients.matrix, Matrix.of_apply]
    fun_prop

theorem grad2_entry_pull (hf : DifferentiableAt ℝ f (A *ᵥ x)) (i j k : Fin 2) :
    grad2 (fun y => (pullCoord A f y).1 i j) x k =
      (Aᵀ * (fderiv ℝ f (A *ᵥ x) (A *ᵥ Pi.single k 1)).matrix * A) i j := by
  change fderiv ℝ (pulledEntry A i j ∘ (f ∘ Matrix.mulVec A)) x (Pi.single k 1) = _
  rw [((pulledEntry A i j).hasFDerivAt.comp x (hf.hasFDerivAt.comp x (mulV A).hasFDerivAt)).fderiv]
  rfl

theorem grad2_entry (hf : DifferentiableAt ℝ f x) (i j k : Fin 2) :
    grad2 (fun y => (f y).1 i j) x k = (fderiv ℝ f x (Pi.single k 1)).1 i j := by
  simpa only [pullCoord_one, MetricCoefficients.matrix, Matrix.of_apply, Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one] using
    (grad2_entry_pull (A := 1) (f := f) (x := x) (by simpa) i j k)

theorem curlVec_pull (hf : DifferentiableAt ℝ f (A *ᵥ x)) :
    curlVec (pullCoord A f) x = A.det • (Aᵀ *ᵥ curlVec f (A *ᵥ x)) := by
  have hh (k : Fin 2) : A *ᵥ Pi.single k 1 =
      A 0 k • Pi.single 0 1 + A 1 k • Pi.single 1 1 := by
    rw [Matrix.mulVec_single]
    funext i
    fin_cases i <;> simp
  funext i
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, curlVec]
  rw [grad2_entry_pull hf, grad2_entry_pull hf, hh, hh]
  simp only [map_add, map_smul, MetricCoefficients.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad2_entry hf,
    Matrix.det_fin_two, Matrix.transpose_apply]
  ring

theorem P_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ x)) :
    normalizedCurl (pullCoord A f) x = normalizedCurl f (A *ᵥ x) := by
  rw [normalizedCurl, curlVec_pull hf, MetricCoefficients.angularNorm_smul, pullCoord, MetricCoefficients.pull_angularNorm _ hA, MetricCoefficients.pull_det,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hA)]
  rfl

theorem det_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n
    (fun d : MetricCoefficients => d.matrix.det) := by
  simp only [Matrix.det_fin_two, MetricCoefficients.matrix, Matrix.of_apply]
  fun_prop

theorem MetricCoefficients.IsPositive.logWeight_contDiffAt {d : MetricCoefficients}
    (h : d.IsPositive) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n MetricCoefficients.logWeight d :=
  (by fun_prop : ContDiffAt ℝ n (fun d : MetricCoefficients => d.2) d).add
    ((det_contDiff.contDiffAt.log h.det_pos.ne').div_const 2)

theorem MetricCoefficients.IsPositive.weight_contDiffAt {d : MetricCoefficients}
    (h : d.IsPositive) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n MetricCoefficients.weight d :=
  h.logWeight_contDiffAt.exp

theorem MetricCoefficients.pull_contDiff (A : Mat) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun d : MetricCoefficients => d.pull A) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    exact (pulledEntry A i j).contDiff
  fun_prop

theorem pullCoord_contDiffAt {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f (A *ᵥ x)) :
    ContDiffAt ℝ n (pullCoord A f) x :=
  (MetricCoefficients.pull_contDiff A).contDiffAt.comp x (hf.comp x (mulV A).contDiff.contDiffAt)

theorem logWeightGradientNorm_pull (hA : A.det ≠ 0) (hf : DifferentiableAt ℝ f (A *ᵥ x))
    (hg : (f (A *ᵥ x)).IsPositive) :
    logWeightGradientNorm (pullCoord A f) x = logWeightGradientNorm f (A *ᵥ x) := by
  have hd : ContinuousAt (fun y => (f (A *ᵥ y)).matrix.det) x :=
    (det_contDiff (n := 1)).continuous.continuousAt.comp
      (hf.continuousAt.comp (mulV A).continuous.continuousAt)
  have he : (fun y => (pullCoord A f y).logWeight) =ᶠ[𝓝 x]
      fun y => (f (A *ᵥ y)).logWeight := by
    filter_upwards [hd.eventually_ne hg.det_pos.ne'] with y hy
    rw [MetricCoefficients.logWeight, MetricCoefficients.logWeight, pullCoord, MetricCoefficients.pull_det, Real.log_mul (pow_ne_zero _ hA) hy,
      Real.log_pow]
    change (f (A *ᵥ y)).2 - Real.log A.det + _ = _
    push_cast
    ring
  have hp : DifferentiableAt ℝ (fun y => (f y).logWeight) (A *ᵥ x) :=
    (hg.logWeight_contDiffAt.differentiableAt (by decide : (1 : WithTop ℕ∞) ≠ 0)).comp _ hf
  rw [logWeightGradientNorm, grad2_congr he, grad2_mulV hp, pullCoord, MetricCoefficients.pull_angularNorm _ hA]
  rfl

end
end Yamabe.Surgery.ToricCorner

end

end

end OAI
