module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import OAI.NumberTheory.Langlands.Schatten.Trace

/-! # Trace duality -/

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

/-- Trace pairing. -/
def pairing : (F →L[𝕜] E) →L[𝕜] TC 𝕜 E F →L[𝕜] 𝕜 :=
  (compL _ _ _ _ (trace 𝕜 E)).comp (postcomp 𝕜 E F E)

variable (S : F →L[𝕜] E)

theorem pairing_apply (T : TC 𝕜 E F) :
    pairing S T = Schatten.trace (S ∘L T.val) :=
  (trace_val (postcomp 𝕜 E F E S T)).symm

theorem pairing_rankOne (y : F) (x : E) :
    pairing S (rankOne 𝕜 y x) = inner 𝕜 x (S y) := by
  rw [pairing_apply, val_rankOne, InnerProductSpace.comp_rankOne, Schatten.trace_rankOne]

theorem norm_pairing : ‖pairing S‖ = ‖S‖ := by
  apply le_antisymm
  · refine (pairing S).opNorm_le_bound (norm_nonneg S) fun T => ?_
    rw [pairing_apply, ← traceNorm_val]
    exact ((T.isTraceClass.comp_left S).norm_trace_le).trans
      (T.isTraceClass.traceNorm_comp_left_le S)
  · refine opNorm_le_of_unit_norm (norm_nonneg _) fun y hy => ?_
    rw [← innerSL_apply_norm 𝕜]
    refine opNorm_le_of_unit_norm (norm_nonneg _) fun x hx => ?_
    rw [innerSL_apply_apply, norm_inner_symm, ← pairing_rankOne]
    simpa [hx, hy] using (pairing S).le_opNorm (rankOne 𝕜 y x)

theorem pairing_surjective :
    Function.Surjective (pairing (𝕜 := 𝕜) (E := E) (F := F)) := by
  intro f
  let b : E →L⋆[𝕜] F →L[𝕜] 𝕜 := (compL _ _ _ _ f).comp (rankOne 𝕜).flip
  let g : E →L[𝕜] F :=
    (InnerProductSpace.toDual 𝕜 F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b
  refine ⟨g.adjoint, ext_clm fun y x => ?_⟩
  rw [pairing_rankOne, adjoint_inner_right]
  change inner 𝕜 ((InnerProductSpace.toDual 𝕜 F).symm (b x)) y = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Bounded operators are the dual of trace class. -/
def dualEquiv : (F →L[𝕜] E) ≃ₗᵢ[𝕜] (TC 𝕜 E F →L[𝕜] 𝕜) :=
  LinearIsometryEquiv.ofSurjective ⟨pairing.toLinearMap, norm_pairing⟩ pairing_surjective

theorem dualEquiv_apply (T : TC 𝕜 E F) :
    dualEquiv S T = Schatten.trace (S ∘L T.val) :=
  pairing_apply S T

end TC

theorem IsTraceClass.exists_witness {T : E →L[𝕜] F} (h : IsTraceClass T) :
    ∃ S : F →L[𝕜] E, ‖S‖ ≤ 1 ∧ trace (S ∘L T) = traceNorm T := by
  obtain ⟨f, hf, hf'⟩ := exists_dual_vector'' 𝕜 h.toTC
  obtain ⟨S, rfl⟩ := TC.dualEquiv.surjective f
  exact ⟨S, by simpa using hf, by simpa only [TC.dualEquiv_apply, val_toTC, norm_toTC] using hf'⟩

theorem IsTraceClass.traceNorm_le_iff {T : E →L[𝕜] F} (h : IsTraceClass T) (C : ℝ) :
    traceNorm T ≤ C ↔ ∀ S : F →L[𝕜] E, ‖S‖ ≤ 1 → ‖trace (S ∘L T)‖ ≤ C := by
  constructor
  · intro ht S hS
    refine (IsTraceClass.norm_trace_le (h.comp_left S)).trans
      ((h.traceNorm_comp_left_le S).trans ?_)
    exact (mul_le_of_le_one_left (traceNorm_nonneg _) hS).trans ht
  · intro ht
    obtain ⟨S, hS, h'⟩ := h.exists_witness
    simpa [h', abs_of_nonneg (traceNorm_nonneg _)] using ht S hS

end OAI.NumberTheory.Langlands.Schatten
