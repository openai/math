module

public import OAI.NumberTheory.Langlands.Schatten.Trace
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Positive operators -/

@[expose] public section

noncomputable section

open scoped ENNReal
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands.Schatten

universe u v

variable {𝕜 : Type u} {E : Type v} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*}

open scoped ComplexOrder

open UniformSpace in
private theorem realize {A : Type v} [AddCommGroup A] [Module 𝕜 A]
    (c : PreInnerProductSpace.Core 𝕜 A) :
    ∃ (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace 𝕜 G) (_ : CompleteSpace G)
      (L : A →ₗ[𝕜] G), ∀ x y, inner 𝕜 (L x) (L y) = c.inner x y := by
  let : SeminormedAddCommGroup A :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup _ _ _ _ _ c
  let := InnerProductSpace.ofCore c
  exact ⟨Completion A, inferInstance, inferInstance, inferInstance,
    Completion.toComplL.toLinearMap, fun x y => Completion.inner_coe x y⟩

variable {T : E →L[𝕜] E}

/-- Positive operators are squares (possibly rectangular). -/
theorem positive_factor (h : T.IsPositive) :
    ∃ (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace 𝕜 G) (_ : CompleteSpace G)
      (S : E →L[𝕜] G), T = S.adjoint ∘L S := by
  let c : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun x y => inner 𝕜 x (T y)
      conj_inner_symm := fun x y => (inner_conj_symm _ _).trans (h.isSymmetric x y)
      re_inner_nonneg := h.re_inner_nonneg_right
      add_left := fun _ _ _ => inner_add_left _ _ _
      smul_left := fun _ _ _ => inner_smul_left _ _ _ }
  obtain ⟨G, hg, hi, hc, L, hL⟩ := realize c
  change ∀ x y, inner 𝕜 (L x) (L y) = inner 𝕜 x (T y) at hL
  have hb (x : E) : ‖L x‖ ≤ Real.sqrt ‖T‖ * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _),
      ← inner_self_eq_norm_sq (𝕜 := 𝕜), hL, sq, mul_left_comm]
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)))
  refine ⟨G, hg, hi, hc, L.mkContinuous _ hb, ?_⟩
  ext y
  exact ext_inner_left 𝕜 fun x => by rw [comp_apply, adjoint_inner_right]; exact (hL x y).symm

theorem eTraceNorm_positive (h : T.IsPositive) (b : HilbertBasis ι 𝕜 E) :
    eTraceNorm T = ∑' i, ‖inner 𝕜 (b i) (T (b i))‖ₑ := by
  obtain ⟨G, hg, hi, hc, S, rfl⟩ := positive_factor h
  rw [eTraceNorm_adjoint_comp_self, eHsNorm_sq S b]
  simp only [comp_apply, adjoint_inner_right, enorm_inner_self]

theorem eTraceNorm_positive' (h : T.IsPositive) (b : HilbertBasis ι 𝕜 E) :
    eTraceNorm T = ∑' i, ENNReal.ofReal (RCLike.re (inner 𝕜 (b i) (T (b i)))) := by
  obtain ⟨G, hg, hi, hc, S, rfl⟩ := positive_factor h
  rw [eTraceNorm_adjoint_comp_self, eHsNorm_sq S b]
  simp only [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq, enorm_sq]

theorem isTraceClass_positive_iff (h : T.IsPositive) (b : HilbertBasis ι 𝕜 E) :
    IsTraceClass T ↔ Summable (fun i => inner 𝕜 (b i) (T (b i))) := by
  refine ⟨fun ht => (ht.hasSum_trace b).summable, fun hs => ?_⟩
  rw [IsTraceClass, eTraceNorm_positive h b]
  simpa using hs.norm.tsum_ofReal_lt_top

theorem trace_positive (h : T.IsPositive) : trace T = traceNorm T := by
  by_cases ht : IsTraceClass T
  · obtain ⟨G, hg, hi, hc, S, rfl⟩ := positive_factor h
    rw [(isTraceClass_adjoint_comp_self.mp ht).trace_adjoint_comp_self, traceNorm,
      eTraceNorm_adjoint_comp_self, ENNReal.toReal_pow, RCLike.ofReal_pow]
    rfl
  · rw [trace, ite_eq_right ht, traceNorm]
    have : eTraceNorm T = ⊤ := by simpa [IsTraceClass] using ht
    simp [this]

theorem trace_nonneg (h : T.IsPositive) : 0 ≤ trace T := by
  rw [trace_positive h]
  exact_mod_cast traceNorm_nonneg T

variable {S : E →L[𝕜] E}

theorem eTraceNorm_add_positive (hS : S.IsPositive) (hT : T.IsPositive) :
    eTraceNorm (S + T) = eTraceNorm S + eTraceNorm T := by
  let b := basis 𝕜 E
  rw [eTraceNorm_positive' (hS.add hT) b, eTraceNorm_positive' hS b, eTraceNorm_positive' hT b,
    ← ENNReal.tsum_add]
  exact tsum_congr fun _ => by rw [add_apply, inner_add_right, map_add,
    ENNReal.ofReal_add (hS.re_inner_nonneg_right _) (hT.re_inner_nonneg_right _)]

theorem eTraceNorm_le_of_le (hS : S.IsPositive) (h : S ≤ T) :
    eTraceNorm S ≤ eTraceNorm T := by
  have hp := ContinuousLinearMap.le_def.mp h
  exact le_self_add.trans_eq ((eTraceNorm_add_positive hS hp).symm.trans
    (congrArg _ (add_sub_cancel _ _)))

theorem trace_comp_nonneg (hS : S.IsPositive) (hT : T.IsPositive) (ht : IsTraceClass T) :
    0 ≤ trace (S ∘L T) := by
  obtain ⟨G, hg, hi, hc, A, rfl⟩ := positive_factor hS
  rw [comp_assoc, ← (ht.comp_left A).trace_comp_comm, comp_assoc]
  exact trace_nonneg (hT.conj_adjoint A)

theorem exists_real_eigen_basis (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (κ : Type (max u v)) (b : HilbertBasis κ 𝕜 E) (a : κ → ℝ),
      ∀ i, T (b i) = (a i : 𝕜) • b i := by
  classical
  obtain ⟨κ, b, a, h⟩ := exists_eigen_basis hc hs
  refine ⟨κ, b, fun i => RCLike.re (inner 𝕜 (b i) (T (b i))), fun i => ?_⟩
  have hi : (RCLike.re (inner 𝕜 (b i) (T (b i))) : 𝕜) = inner 𝕜 (b i) (T (b i)) :=
    hs.coe_re_inner_self_apply _
  rw [hi, h, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl, mul_one]

theorem TC.hasSum_rankOne_of_singular (T : TC 𝕜 E F) {b : HilbertBasis ι 𝕜 E}
    (h : Singular T.val b) :
    HasSum (fun i => TC.rankOne 𝕜 (T.val (b i)) (b i)) T := by
  apply TC.hasSum_of_val (Summable.of_norm ?_)
  · simp only [TC.val_rankOne]
    exact T.isTraceClass.isHS.hasSum_rankOne b
  · simpa [b.orthonormal.norm_eq_one] using (h.hasSum T.isTraceClass).summable

namespace TC

theorem spectral_sum (T : TC 𝕜 E E) (hs : T.val.IsSymmetric) :
    ∃ (κ : Type (max u v)) (b : HilbertBasis κ 𝕜 E) (a : κ → ℝ),
      (∀ i, T.val (b i) = (a i : 𝕜) • b i) ∧
      HasSum (fun i => |a i|) ‖T‖ ∧
      HasSum (fun i => (a i : 𝕜) • rankOne 𝕜 (b i) (b i)) T := by
  obtain ⟨κ, b, a, h⟩ := exists_real_eigen_basis T.isTraceClass.isCompactOperator hs
  have hh : Singular T.val b := by
    intro i j hij
    rw [h, h, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  refine ⟨κ, b, a, h, ?_, ?_⟩
  · simpa [h, norm_smul, b.orthonormal.norm_eq_one] using hh.hasSum T.isTraceClass
  · simpa [h] using T.hasSum_rankOne_of_singular hh

theorem positive_sum (T : TC 𝕜 E E) (hp : T.val.IsPositive) :
    ∃ (κ : Type (max u v)) (x : κ → E),
      HasSum (fun i => ‖x i‖ ^ 2) ‖T‖ ∧ HasSum (fun i => rankOne 𝕜 (x i) (x i)) T := by
  classical
  obtain ⟨κ, b, a, h, hn, hs⟩ := T.spectral_sum hp.isSymmetric
  have ha (i) : 0 ≤ a i := by
    have hh := hp.re_inner_nonneg_right (b i)
    rw [h, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl, mul_one] at hh
    simpa using hh
  refine ⟨κ, fun i => (Real.sqrt (a i) : 𝕜) • b i, hn.congr_fun fun i => ?_,
    hs.congr_fun fun i => ?_⟩
  · simp [norm_smul, b.orthonormal.norm_eq_one, Real.sq_sqrt (ha i), abs_of_nonneg (ha i)]
  · simp [smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt (ha i)]

end TC

end OAI.NumberTheory.Langlands.Schatten
