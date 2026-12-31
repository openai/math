module

public import OAI.NumberTheory.Langlands.Schatten.Singular
public import OAI.NumberTheory.Langlands.Schatten.HSIdeal

/-! # Trace of trace-class operators -/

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

namespace TC

open Langlands

variable (b : HilbertBasis ι 𝕜 E)

section
omit [CompleteSpace E]

theorem summable_diag (T : TC 𝕜 E E) : Summable (fun i => inner 𝕜 (b i) (T.val (b i))) := by
  have h := (b.orthonormal.bessel.tsum_le_eTraceNorm b.orthonormal.bessel T.val).trans_lt
    T.isTraceClass.eTraceNorm_lt_top
  apply Summable.of_norm
  simpa using ENNReal.summable_toReal h.ne

theorem norm_diag_le (T : TC 𝕜 E E) :
    ‖∑' i, inner 𝕜 (b i) (T.val (b i))‖ ≤ 1 * ‖T‖ := by
  rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm]
  exact enorm_tsum_le_tsum_enorm.trans
    ((b.orthonormal.bessel.tsum_le_eTraceNorm b.orthonormal.bessel T.val).trans_eq
      T.eTraceNorm_val)

/-- Trace in one basis. -/
def traceBasis : TC 𝕜 E E →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun T => ∑' i, inner 𝕜 (b i) (T.val (b i))
      map_add' := fun S T => by simpa only [StrongerNorm.Space.val_add, add_apply,
        inner_add_right] using (S.summable_diag b).tsum_add (T.summable_diag b)
      map_smul' := by intros; simp [inner_smul_right, tsum_mul_left] }
    1 (norm_diag_le b)

theorem hasSum_traceBasis (T : TC 𝕜 E E) :
    HasSum (fun i => inner 𝕜 (b i) (T.val (b i))) (traceBasis b T) :=
  (summable_diag b T).hasSum

theorem traceBasis_rankOne (y x : E) : traceBasis b (rankOne 𝕜 y x) = inner 𝕜 x y :=
  (hasSum_traceBasis b _).unique ((b.hasSum_inner_mul_inner x y).congr_fun fun i => by
    rw [val_rankOne, InnerProductSpace.rankOne_apply, inner_smul_right])

end

variable (𝕜 E) in
/-- Trace on trace class. -/
def trace : TC 𝕜 E E →L[𝕜] 𝕜 := traceBasis (basis 𝕜 E)

variable (𝕜 E) in
theorem norm_trace_le : ‖trace 𝕜 E‖ ≤ 1 :=
  (trace 𝕜 E).opNorm_le_bound zero_le_one (norm_diag_le _)

@[simp] theorem trace_val (T : TC 𝕜 E E) : Schatten.trace T.val = trace 𝕜 E T := by
  rw [Schatten.trace, ite_eq_left T.isTraceClass]
  rfl

@[simp] theorem trace_rankOne (y x : E) : trace 𝕜 E (rankOne 𝕜 y x) = inner 𝕜 x y :=
  traceBasis_rankOne _ _ _

theorem traceBasis_eq : traceBasis b = trace 𝕜 E :=
  ext_clm fun _ _ => by rw [traceBasis_rankOne, trace_rankOne]

theorem hasSum_trace (T : TC 𝕜 E E) :
    HasSum (fun i => inner 𝕜 (b i) (T.val (b i))) (trace 𝕜 E T) := by
  rw [← traceBasis_eq b]
  exact hasSum_traceBasis b T

end TC

variable {S T : E →L[𝕜] E}

namespace IsTraceClass

@[simp] theorem trace_toTC (h : IsTraceClass T) : TC.trace 𝕜 E h.toTC = trace T :=
  h.toTC.trace_val.symm

theorem norm_trace_le (h : IsTraceClass T) : ‖trace T‖ ≤ traceNorm T := by
  simpa using (TC.trace 𝕜 E).le_of_opNorm_le (TC.norm_trace_le 𝕜 E) h.toTC

/-- The basis-independent trace formula. -/
theorem hasSum_trace (h : IsTraceClass T) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i => inner 𝕜 (b i) (T (b i))) (trace T) := by
  simpa only [trace_toTC, val_toTC] using h.toTC.hasSum_trace b

theorem trace_add (hS : IsTraceClass S) (hT : IsTraceClass T) :
    trace (S + T) = trace S + trace T := by
  simpa using (hS.toTC + hT.toTC).trace_val

theorem trace_sub (hS : IsTraceClass S) (hT : IsTraceClass T) :
    trace (S - T) = trace S - trace T := by
  simpa using (hS.toTC - hT.toTC).trace_val

theorem trace_smul (h : IsTraceClass T) (c : 𝕜) : trace (c • T) = c • trace T := by
  simpa using (c • h.toTC).trace_val

end IsTraceClass

@[simp] theorem trace_zero : trace (0 : E →L[𝕜] E) = 0 := by simp [trace]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem trace_neg (T : E →L[𝕜] E) : trace (-T) = -trace T := by
  simp [trace, IsTraceClass, tsum_neg]
  split <;> simp

open scoped ComplexConjugate

@[simp] theorem trace_adjoint (T : E →L[𝕜] E) :
    trace T.adjoint = conj (trace T) := by
  by_cases h : IsTraceClass T
  · rw [trace, trace, ite_eq_left h.adjoint, ite_eq_left h]
    change _ = star _
    rw [tsum_star]
    exact tsum_congr fun i => (adjoint_inner_right _ _ _).trans (inner_conj_symm _ _).symm
  · rw [trace, trace, ite_eq_right ((not_congr isTraceClass_adjoint).mpr h), ite_eq_right h, map_zero]

open InnerProductSpace

variable (𝕜) in
@[simp] theorem trace_rankOne (y x : E) : trace (rankOne 𝕜 y x) = inner 𝕜 x y := by
  simpa using (TC.rankOne 𝕜 y x).trace_val

theorem TC.trace_postcomp (T : TC 𝕜 E F) (S : F →L[𝕜] E) :
    TC.trace 𝕜 E (TC.postcomp _ _ _ _ S T) = TC.trace 𝕜 F (TC.precomp _ _ _ _ S T) := by
  have h : TC.trace 𝕜 E ∘L TC.postcomp _ _ _ _ S =
      TC.trace 𝕜 F ∘L TC.precomp _ _ _ _ S := by
    refine TC.ext_clm fun y x => ?_
    simp only [comp_apply, ← TC.trace_val, TC.val_postcomp, TC.val_precomp, TC.val_rankOne,
      comp_rankOne, rankOne_comp, Schatten.trace_rankOne, adjoint_inner_left]
  exact DFunLike.congr_fun h T

theorem IsTraceClass.trace_comp_comm {T : E →L[𝕜] F} (h : IsTraceClass T) (S : F →L[𝕜] E) :
    trace (T ∘L S) = trace (S ∘L T) := by
  simpa only [← TC.trace_val, TC.val_postcomp, TC.val_precomp, val_toTC]
    using (TC.trace_postcomp h.toTC S).symm

namespace HS

theorem inner_eq_trace (S T : HS 𝕜 E F) : inner 𝕜 S T = trace (S.val.adjoint ∘L T.val) :=
  (S.hasSum_inner T (basis 𝕜 E)).unique
    (((S.isHS.adjoint.isTraceClass_comp T.isHS).hasSum_trace _).congr_fun fun _ =>
      (adjoint_inner_right _ _ _).symm)

theorem trace_comp_comm (S : HS 𝕜 F E) (T : HS 𝕜 E F) :
    trace (S.val ∘L T.val) = trace (T.val ∘L S.val) := by
  let b := basis 𝕜 E
  have h := (TC.trace 𝕜 F).hasSum
    (((compTC 𝕜 F E F).flip S).hasSum (T.hasSum_rankOne b))
  simp only [flip_apply, ← TC.trace_val, val_compTC, val_rankOne, rankOne_comp,
    trace_rankOne, adjoint_inner_left] at h
  exact ((S.isHS.isTraceClass_comp T.isHS).hasSum_trace b).unique h

theorem inner_adjoint (S T : HS 𝕜 E F) :
    inner 𝕜 (adjoint S) (adjoint T) = inner 𝕜 T S := by
  rw [inner_eq_trace, inner_eq_trace, val_adjoint, ContinuousLinearMap.adjoint_adjoint]
  simpa only [val_adjoint] using trace_comp_comm S (adjoint T)

end HS

theorem IsHS.trace_comp_comm {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hS : IsHS S) (hT : IsHS T) :
    trace (S ∘L T) = trace (T ∘L S) :=
  HS.trace_comp_comm hS.toHS hT.toHS

theorem IsHS.trace_adjoint_comp_self {T : E →L[𝕜] F} (h : IsHS T) :
    trace (T.adjoint ∘L T) = (hsNorm T : 𝕜) ^ 2 := by
  simpa only [val_toHS, inner_self_eq_norm_sq_to_K, norm_toHS]
    using (h.toHS.inner_eq_trace h.toHS).symm

end OAI.NumberTheory.Langlands.Schatten
