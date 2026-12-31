module

public import OAI.NumberTheory.Langlands.SchattenFinite
public import OAI.NumberTheory.Langlands.Schatten.Block

/-! # Finite-dimensional blocks -/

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

open Module

variable {A : ι → Type*}
  [∀ i, NormedAddCommGroup (A i)] [∀ i, InnerProductSpace 𝕜 (A i)]
  [∀ i, CompleteSpace (A i)] [∀ i, FiniteDimensional 𝕜 (A i)]
  {U : ∀ i, A i →ₗᵢ[𝕜] E}
  {T : E →L[𝕜] E} {S : ∀ i, A i →L[𝕜] A i}

namespace Blocks

theorem finite_isTraceClass_iff (h : Blocks U U T S) :
    IsTraceClass T ↔ Summable (fun i => traceNorm (S i)) :=
  h.isTraceClass_iff.trans (and_iff_right (fun _ => isTraceClass_of_finite_dom _))

theorem isTraceClass_of_summable (h : Blocks U U T S)
    (hs : Summable (fun i => finrank 𝕜 (A i) * ‖S i‖)) :
    IsTraceClass T :=
  h.finite_isTraceClass_iff.mpr (hs.of_nonneg_of_le (fun _ => traceNorm_nonneg _)
    fun _ => traceNorm_le_finite_dom _)

theorem hasSum_linearMap_trace (h : Blocks U U T S) (ht : IsTraceClass T) :
    HasSum (fun i => LinearMap.trace 𝕜 _ (S i).toLinearMap) (trace T) :=
  (h.hasSum_trace ht).congr_fun (fun _ => (trace_eq _).symm)

end Blocks

variable (𝕜 E) in
theorem trace_id [FiniteDimensional 𝕜 E] :
    trace (ContinuousLinearMap.id 𝕜 E) = finrank 𝕜 E :=
  (trace_eq _).trans (LinearMap.trace_id _ _)

variable {s : ι → 𝕜} (hu : IsHilbertSum 𝕜 A U)
  (h : ∀ (i : ι) (a : A i), T (U i a) = s i • U i a)
include hu h

omit [∀ i, CompleteSpace (A i)] [∀ i, FiniteDimensional 𝕜 (A i)] in
theorem blocks_scalar :
    Blocks U U T (fun i => s i • ContinuousLinearMap.id 𝕜 (A i)) :=
  ⟨hu, hu.OrthogonalFamily, fun i a => by simp [h]⟩

theorem isTraceClass_scalar_iff :
    IsTraceClass T ↔ Summable (fun i => finrank 𝕜 (A i) * s i) := by
  rw [(blocks_scalar hu h).finite_isTraceClass_iff, ← summable_norm_iff (f := fun i => finrank 𝕜 (A i) * s i)]
  simp [traceNorm_smul, traceNorm_id, mul_comm]

theorem trace_scalar (ht : IsTraceClass T) :
    HasSum (fun i => finrank 𝕜 (A i) * s i) (trace T) := by
  simpa only [(isTraceClass_id _ _).trace_smul, trace_id, smul_eq_mul, mul_comm]
    using (blocks_scalar hu h).hasSum_trace ht

end OAI.NumberTheory.Langlands.Schatten
