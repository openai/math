module

public import OAI.NumberTheory.Langlands.Schatten.Trace

/-! # Realification

To avoid diamonds these lemmas work with any real inner product space
structure on the complex space. If none provided one may use
`InnerProductSpace.complexToReal` as local instance.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal

variable {E F ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F]

theorem OAI.NumberTheory.Langlands.real_inner_eq (x y : E) : inner ℝ x y = (inner ℂ x y).re := by
  have h := (norm_add_sq (𝕜 := ℝ) x y).symm.trans (norm_add_sq (𝕜 := ℂ) x y)
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel (add_right_cancel h))

variable [CompleteSpace E] [CompleteSpace F]

namespace OAI.NumberTheory.Langlands.HilbertBasis
open _root_.HilbertBasis

open Langlands

/-- Real basis from a complex basis. -/
def realify (b : HilbertBasis ι ℂ E) : HilbertBasis (ι ⊕ ι) ℝ E :=
  mkTotal (v := Sum.elim b (fun i => Complex.I • b i)) (by
    classical
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j) <;>
      simp [real_inner_eq, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp b.orthonormal] <;>
      split <;> simp) (by
    intro x hx
    refine b.total_inner _ fun i => Complex.ext ?_ ?_
    · simpa [real_inner_eq] using hx (.inl i)
    · simpa [real_inner_eq, inner_smul_left] using hx (.inr i))

@[simp] theorem realify_inl (b : HilbertBasis ι ℂ E) (i : ι) :
    b.realify (.inl i) = b i := by simp [realify]

@[simp] theorem realify_inr (b : HilbertBasis ι ℂ E) (i : ι) :
    b.realify (.inr i) = Complex.I • b i := by simp [realify]

end OAI.NumberTheory.Langlands.HilbertBasis

namespace OAI.NumberTheory.Langlands.Schatten

open Langlands

variable (T : E →L[ℂ] F)

theorem adjoint_restrictScalars :
    (T.restrictScalars ℝ).adjoint = T.adjoint.restrictScalars ℝ := by
  ext y
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right, real_inner_eq, real_inner_eq]
  exact congrArg Complex.re (adjoint_inner_right T x y).symm

theorem Singular.realify {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E} (h : Singular T b) :
    Singular (T.restrictScalars ℝ) b.realify := by
  rw [singular_iff, adjoint_restrictScalars]
  have h' (i : ι) : T.adjoint (T (b i)) = ‖T (b i)‖ ^ 2 • b i := by
    rw [singular_iff.mp h i, ← RCLike.ofReal_pow]
    exact IsScalarTower.algebraMap_smul ℂ _ _
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rintro (i | i)
  · rw [HilbertBasis.realify_inl]
    exact h' i
  · rw [HilbertBasis.realify_inr]
    change T.adjoint (T _) = ‖T _‖ ^ 2 • _
    rw [map_smul, map_smul, h' i, norm_smul, Complex.norm_I, one_mul, smul_comm]

theorem eHsNorm_restrictScalars_sq :
    eHsNorm (T.restrictScalars ℝ) ^ 2 = 2 * eHsNorm T ^ 2 := by
  let b := basis ℂ E
  rw [eHsNorm_sq _ b.realify, eHsNorm_sq _ b,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have h : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm]; simp
  simp [h, enorm_smul, two_mul]

theorem hsNorm_restrictScalars :
    hsNorm (T.restrictScalars ℝ) = Real.sqrt 2 * hsNorm T := by
  apply (sq_eq_sq₀ (hsNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa [hsNorm, ENNReal.toReal_pow, ENNReal.toReal_mul]
    using congrArg ENNReal.toReal (eHsNorm_restrictScalars_sq T)

theorem isHS_restrictScalars : IsHS (T.restrictScalars ℝ) ↔ IsHS T := by
  have h := congrArg (· < ⊤) (eHsNorm_restrictScalars_sq T)
  by_cases hz : eHsNorm T = 0 <;>
    simpa [hz, IsHS, ENNReal.pow_lt_top_iff, ENNReal.mul_lt_top_iff] using h

theorem eTraceNorm_restrictScalars :
    eTraceNorm (T.restrictScalars ℝ) = 2 * eTraceNorm T := by
  by_cases h : IsCompactOperator T
  · obtain ⟨κ, b, hb⟩ := exists_singular h
    rw [hb.realify.eTraceNorm_eq, hb.eTraceNorm_eq,
      Summable.tsum_sum ENNReal.summable ENNReal.summable]
    have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm]; simp
    simp [hI, enorm_smul, two_mul]
  · have hc : ¬ IsTraceClass T := fun ht => h ht.isCompactOperator
    have hr : ¬ IsTraceClass (T.restrictScalars ℝ) := fun ht => h ht.isCompactOperator
    simp [IsTraceClass] at hc hr
    simp [hc, hr]

theorem traceNorm_restrictScalars :
    traceNorm (T.restrictScalars ℝ) = 2 * traceNorm T := by
  simp [traceNorm, eTraceNorm_restrictScalars, ENNReal.toReal_mul]

theorem isTraceClass_restrictScalars : IsTraceClass (T.restrictScalars ℝ) ↔ IsTraceClass T := by
  simp [IsTraceClass, eTraceNorm_restrictScalars, ENNReal.mul_lt_top_iff]
  intro h
  simp [h]

theorem trace_restrictScalars (S : E →L[ℂ] E) :
    trace (S.restrictScalars ℝ) = 2 * (trace S).re := by
  by_cases h : IsTraceClass S
  · let b := basis ℂ E
    have hc := Complex.reCLM.hasSum (h.hasSum_trace b)
    rw [two_mul]
    refine (((isTraceClass_restrictScalars S).mpr h).hasSum_trace b.realify).unique ?_
    apply HasSum.sum
    · simpa [Function.comp_def, real_inner_eq] using hc
    · simpa [Function.comp_def, real_inner_eq, inner_smul_left, inner_smul_right,
        ← mul_assoc] using hc
  · have hr := mt (isTraceClass_restrictScalars S).mp h
    rw [trace, trace, ite_eq_right hr, ite_eq_right h]
    simp

namespace TC

/-- Forget complex structure of a TC operator. -/
def realify : TC ℂ E F →L[ℝ] TC ℝ E F :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun T => ⟨T.val.restrictScalars ℝ, (isTraceClass_restrictScalars _).mpr T.isTraceClass⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (AddMonoidHomClass.continuous_of_bound _ (2) (fun T =>
      (traceNorm_restrictScalars T.val).le))

@[simp] theorem val_realify (T : TC ℂ E F) :
    (realify T).val = T.val.restrictScalars ℝ := rfl

@[simp] theorem norm_realify (T : TC ℂ E F) :
    ‖realify T‖ = 2 * ‖T‖ := by
  rw [← traceNorm_val, val_realify, traceNorm_restrictScalars, traceNorm_val]

end TC

namespace HS

/-- Forget complex structure of a HS operator. -/
def realify : HS ℂ E F →L[ℝ] HS ℝ E F :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun T => ⟨T.val.restrictScalars ℝ, (isHS_restrictScalars _).mpr T.isHS⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (AddMonoidHomClass.continuous_of_bound _ (Real.sqrt 2) (fun T =>
      (hsNorm_restrictScalars T.val).le))

@[simp] theorem val_realify (T : HS ℂ E F) :
    (realify T).val = T.val.restrictScalars ℝ := rfl

@[simp] theorem norm_realify (T : HS ℂ E F) :
    ‖realify T‖ = Real.sqrt 2 * ‖T‖ := by
  rw [← hsNorm_val, val_realify, hsNorm_restrictScalars, hsNorm_val]

end HS

theorem HS.inner_realify (S T : HS ℂ E F) :
    inner ℝ (realify S) (realify T) = 2 * (inner ℂ S T).re := by
  rw [inner_eq_trace, inner_eq_trace, val_realify, val_realify, adjoint_restrictScalars]
  exact trace_restrictScalars (S.val.adjoint ∘L T.val)

open InnerProductSpace

omit [CompleteSpace E] [CompleteSpace F] in
theorem restrictScalars_rankOne (y : F) (x : E) :
    (rankOne ℂ y x).restrictScalars ℝ =
      rankOne ℝ y x + rankOne ℝ (Complex.I • y) (Complex.I • x) := by
  ext z
  change inner ℂ x z • y = inner ℝ x z • y +
    inner ℝ (Complex.I • x) z • (Complex.I • y)
  rw [real_inner_eq, real_inner_eq, inner_smul_left,
    show (starRingEnd ℂ Complex.I * inner ℂ x z).re = (inner ℂ x z).im by simp,
    ← IsScalarTower.algebraMap_smul ℂ (inner ℂ x z).re,
    ← IsScalarTower.algebraMap_smul ℂ (inner ℂ x z).im, ← mul_smul, ← add_smul]
  exact congrArg (· • y) (Complex.re_add_im _).symm

end OAI.NumberTheory.Langlands.Schatten
