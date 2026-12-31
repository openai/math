module

public import OAI.NumberTheory.Langlands.Schatten.Trace
public import OAI.NumberTheory.Langlands.SingularValuesBasic
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Finite-dimensional Schatten norm and trace formulas -/

@[expose] public section

noncomputable section

open scoped ENNReal
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands.StrongerNorm

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  (p : StrongerNorm 𝕜 A)

instance [FiniteDimensional 𝕜 A] : FiniteDimensional 𝕜 p.Space :=
  FiniteDimensional.of_injective p.valL.toLinearMap Space.val_injective

/-- If the stronger norm is finite everywhere, it is equivalent. -/
def equiv [CompleteSpace A] (h : ∀ a, p.gauge a < ⊤) : A ≃L[𝕜] p.Space :=
  (LinearEquiv.toContinuousLinearEquivOfContinuous
    { p.valL.toLinearMap with
      invFun := fun a => ⟨a, h a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    p.valL.continuous).symm

end OAI.NumberTheory.Langlands.StrongerNorm

namespace OAI.NumberTheory.Langlands.Schatten

open Langlands

universe u v

variable {𝕜 : Type u} {E : Type v} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*}

open Module

variable (T : E →L[𝕜] F)

section
variable (𝕜 E) [FiniteDimensional 𝕜 E]
local notation "I" => ContinuousLinearMap.id 𝕜 E

theorem eHsNorm_id_sq : eHsNorm I ^ 2 = finrank 𝕜 E := by
  let b := (stdOrthonormalBasis 𝕜 E).toHilbertBasis
  rw [eHsNorm_sq _ b, tsum_fintype]
  simp [b.orthonormal.enorm_eq_one]

theorem eTraceNorm_id : eTraceNorm I = finrank 𝕜 E := by
  simpa only [adjoint_id, comp_id, eHsNorm_id_sq] using eTraceNorm_adjoint_comp_self I

theorem traceNorm_id : traceNorm I = finrank 𝕜 E := by simp [traceNorm, eTraceNorm_id]

theorem hsNorm_id : hsNorm I = Real.sqrt (finrank 𝕜 E) := by
  rw [← Real.sqrt_sq (hsNorm_nonneg _), hsNorm, ← ENNReal.toReal_pow, eHsNorm_id_sq]
  simp

theorem isTraceClass_id : IsTraceClass I := by simp [IsTraceClass, eTraceNorm_id]

end

section
variable [FiniteDimensional 𝕜 E]

theorem isTraceClass_of_finite_dom : IsTraceClass T := by
  simpa using (isTraceClass_id 𝕜 E).comp_left T

theorem isHS_of_finite_dom : IsHS T := (isTraceClass_of_finite_dom T).isHS

theorem hsNorm_le_finite_dom : hsNorm T ≤ Real.sqrt (finrank 𝕜 E) * ‖T‖ := by
  rw [mul_comm]
  simpa [hsNorm_id] using (isTraceClass_id 𝕜 E).isHS.hsNorm_comp_left_le T

theorem traceNorm_le_finite_dom : traceNorm T ≤ finrank 𝕜 E * ‖T‖ := by
  rw [mul_comm]
  simpa [traceNorm_id] using (isTraceClass_id 𝕜 E).traceNorm_comp_left_le T

theorem traceNorm_le_hsNorm_finite_dom :
    traceNorm T ≤ Real.sqrt (finrank 𝕜 E) * hsNorm T := by
  rw [mul_comm]
  simpa [hsNorm_id] using (isHS_of_finite_dom T).traceNorm_comp_le (isTraceClass_id 𝕜 E).isHS

/-- Compatibility with finite-dimensional trace. -/
theorem trace_eq (S : E →L[𝕜] E) : trace S = LinearMap.trace 𝕜 E S.toLinearMap := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simpa [tsum_fintype] using
    ((isTraceClass_of_finite_dom S).hasSum_trace b.toHilbertBasis).tsum_eq.symm

end

section
variable [FiniteDimensional 𝕜 F]

theorem isTraceClass_of_finite_cod : IsTraceClass T := by
  simpa using isTraceClass_of_finite_dom T.adjoint

theorem isHS_of_finite_cod : IsHS T := by
  simpa using isHS_of_finite_dom T.adjoint

theorem hsNorm_le_finite_cod : hsNorm T ≤ Real.sqrt (finrank 𝕜 F) * ‖T‖ := by
  simpa using hsNorm_le_finite_dom T.adjoint

theorem traceNorm_le_finite_cod : traceNorm T ≤ finrank 𝕜 F * ‖T‖ := by
  simpa using traceNorm_le_finite_dom T.adjoint

theorem traceNorm_le_hsNorm_finite_cod :
    traceNorm T ≤ Real.sqrt (finrank 𝕜 F) * hsNorm T := by
  simpa using traceNorm_le_hsNorm_finite_dom T.adjoint

end

section
variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {n : ℕ} (hn : finrank 𝕜 E = n)

omit [CompleteSpace F] in
theorem singular_singularBasis :
    Singular T (T.toLinearMap.singularBasis hn).toHilbertBasis := by
  intro i j h
  rw [OrthonormalBasis.coe_toHilbertBasis]
  exact T.toLinearMap.orthogonal_apply_singularBasis hn h

include hn

omit [CompleteSpace F] in
theorem traceNorm_eq_sum :
    traceNorm T = ∑ i : Fin n, T.toLinearMap.singularValues i := by
  rw [(singular_singularBasis T hn).traceNorm_eq, tsum_fintype, OrthonormalBasis.coe_toHilbertBasis]
  exact Finset.sum_congr rfl fun i _ => T.toLinearMap.norm_apply_singularBasis hn i

theorem hsNorm_sq_eq_sum :
    hsNorm T ^ 2 = ∑ i : Fin n, T.toLinearMap.singularValues i ^ 2 := by
  rw [hsNorm_sq T (T.toLinearMap.singularBasis hn).toHilbertBasis, tsum_fintype,
    OrthonormalBasis.coe_toHilbertBasis]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (T.toLinearMap.norm_apply_singularBasis hn i)

end

namespace TC

section
variable [FiniteDimensional 𝕜 E]

variable (𝕜 E F) in
/-- Equivalence when the domain is finite dimensional. -/
def ofFiniteDom : (E →L[𝕜] F) ≃L[𝕜] TC 𝕜 E F :=
  (traceStronger 𝕜 E F).equiv fun _ => isTraceClass_of_finite_dom _

@[simp] theorem val_ofFiniteDom : (ofFiniteDom 𝕜 E F T).val = T := rfl

@[simp] theorem symm_ofFiniteDom (A : TC 𝕜 E F) :
    (ofFiniteDom 𝕜 E F).symm A = A.val := rfl

@[simp] theorem norm_ofFiniteDom : ‖ofFiniteDom 𝕜 E F T‖ = traceNorm T := rfl

theorem continuous_traceNorm_finite_dom :
    Continuous (traceNorm (𝕜 := 𝕜) (E := E) (F := F)) :=
  (ofFiniteDom 𝕜 E F).continuous.norm

end

section
variable [FiniteDimensional 𝕜 F]

variable (𝕜 E F) in
/-- Equivalence when the codomain is finite dimensional. -/
def ofFiniteCod : (E →L[𝕜] F) ≃L[𝕜] TC 𝕜 E F :=
  (traceStronger 𝕜 E F).equiv fun _ => isTraceClass_of_finite_cod _

@[simp] theorem val_ofFiniteCod : (ofFiniteCod 𝕜 E F T).val = T := rfl

@[simp] theorem symm_ofFiniteCod (A : TC 𝕜 E F) :
    (ofFiniteCod 𝕜 E F).symm A = A.val := rfl

@[simp] theorem norm_ofFiniteCod : ‖ofFiniteCod 𝕜 E F T‖ = traceNorm T := rfl

theorem continuous_traceNorm_finite_cod :
    Continuous (traceNorm (𝕜 := 𝕜) (E := E) (F := F)) :=
  (ofFiniteCod 𝕜 E F).continuous.norm

end

end TC

namespace HS

section
variable [FiniteDimensional 𝕜 E]

variable (𝕜 E F) in
/-- Equivalence when the domain is finite dimensional. -/
def ofFiniteDom : (E →L[𝕜] F) ≃L[𝕜] HS 𝕜 E F :=
  (hsStronger 𝕜 E F).equiv fun _ => isHS_of_finite_dom _

@[simp] theorem val_ofFiniteDom : (ofFiniteDom 𝕜 E F T).val = T := rfl

@[simp] theorem symm_ofFiniteDom (A : HS 𝕜 E F) :
    (ofFiniteDom 𝕜 E F).symm A = A.val := rfl

@[simp] theorem norm_ofFiniteDom : ‖ofFiniteDom 𝕜 E F T‖ = hsNorm T := rfl

theorem continuous_hsNorm_finite_dom :
    Continuous (hsNorm (𝕜 := 𝕜) (E := E) (F := F)) :=
  (ofFiniteDom 𝕜 E F).continuous.norm

end

section
variable [FiniteDimensional 𝕜 F]

variable (𝕜 E F) in
/-- Equivalence when the codomain is finite dimensional. -/
def ofFiniteCod : (E →L[𝕜] F) ≃L[𝕜] HS 𝕜 E F :=
  (hsStronger 𝕜 E F).equiv fun _ => isHS_of_finite_cod _

@[simp] theorem val_ofFiniteCod : (ofFiniteCod 𝕜 E F T).val = T := rfl

@[simp] theorem symm_ofFiniteCod (A : HS 𝕜 E F) :
    (ofFiniteCod 𝕜 E F).symm A = A.val := rfl

@[simp] theorem norm_ofFiniteCod : ‖ofFiniteCod 𝕜 E F T‖ = hsNorm T := rfl

theorem continuous_hsNorm_finite_cod :
    Continuous (hsNorm (𝕜 := 𝕜) (E := E) (F := F)) :=
  (ofFiniteCod 𝕜 E F).continuous.norm

end

end HS

end OAI.NumberTheory.Langlands.Schatten
