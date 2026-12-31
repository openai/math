module

public import OAI.NumberTheory.Langlands.Schatten.Isometry

/-! # Orthogonal blocks -/

@[expose] public section

noncomputable section

open scoped ENNReal
open ContinuousLinearMap

namespace OAI.NumberTheory.Langlands.Schatten

open Langlands

universe u v

variable {𝕜 : Type u} {E : Type v} {F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {ι : Type*}

variable {A B : ι → Type*}
  [∀ i, NormedAddCommGroup (A i)] [∀ i, InnerProductSpace 𝕜 (A i)] [∀ i, CompleteSpace (A i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace 𝕜 (B i)] [∀ i, CompleteSpace (B i)]
  {U : ∀ i, A i →ₗᵢ[𝕜] E} {V : ∀ i, B i →ₗᵢ[𝕜] F}

local postfix:max "°ₗ" => LinearIsometry.toContinuousLinearMap

section hs
variable (hu : IsHilbertSum 𝕜 A U)
include hu

/-- Hilbert–Schmidt norm squared, summing over block columns. -/
theorem eHsNorm_sq_columns (T : E →L[𝕜] F) :
    eHsNorm T ^ 2 = ∑' i, eHsNorm (T ∘L (U i)°ₗ) ^ 2 := by
  rw [eHsNorm_sq T (hu.hilbertBasis fun i => basis 𝕜 _), ENNReal.tsum_sigma']
  simp only [IsHilbertSum.hilbertBasis_apply]
  exact tsum_congr fun i => (eHsNorm_sq (T ∘L (U i)°ₗ) (basis 𝕜 _)).symm

theorem eHsNorm_sq_rows (T : F →L[𝕜] E) :
    eHsNorm T ^ 2 = ∑' i, eHsNorm (((U i)°ₗ).adjoint ∘L T) ^ 2 := by
  rw [← eHsNorm_adjoint, eHsNorm_sq_columns hu]
  refine tsum_congr fun i => ?_
  rw [← eHsNorm_adjoint, adjoint_comp, adjoint_adjoint]

end hs

theorem IsTraceClass.hasSum_compression {T : E →L[𝕜] E} (ht : IsTraceClass T)
    (hu : IsHilbertSum 𝕜 A U) :
    HasSum (fun i => trace (((U i)°ₗ).adjoint ∘L T ∘L (U i)°ₗ)) (trace T) := by
  refine (ht.hasSum_trace (hu.hilbertBasis fun i => basis 𝕜 _)).sigma fun i => ?_
  refine (((ht.comp _).comp_left _).hasSum_trace (basis 𝕜 _)).congr_fun fun j => ?_
  rw [IsHilbertSum.hilbertBasis_apply, comp_apply, adjoint_inner_right]
  rfl

/-! ## Compression inequality -/

theorem tsum_adjoint_sq_le (hu : OrthogonalFamily 𝕜 A U) (x : E) :
    ∑' i, ‖((U i)°ₗ).adjoint x‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  have h := (hu.orthonormal_sigma_orthonormal fun i => (basis 𝕜 (A i)).orthonormal).bessel
  calc
    _ = ∑' p : Σ i, index 𝕜 (A i), ‖inner 𝕜 (U p.1 (basis 𝕜 _ p.2)) x‖ₑ ^ 2 := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun i => ?_
      rw [← parseval (basis 𝕜 _)]
      refine tsum_congr fun j => ?_
      rw [adjoint_inner_right]
      rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_eq_iSup_sum]
      exact iSup_le fun s => h.enorm s x

open InnerProductSpace

theorem tsum_eTraceNorm_rankOne_le
    (hu : OrthogonalFamily 𝕜 A U) (hv : OrthogonalFamily 𝕜 B V) (y : F) (x : E) :
    ∑' i, eTraceNorm (((V i)°ₗ).adjoint ∘L rankOne 𝕜 y x ∘L (U i)°ₗ) ≤ ‖y‖ₑ * ‖x‖ₑ := by
  simp only [rankOne_comp, comp_rankOne, eTraceNorm_rankOne]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have he : ∑ i ∈ s, ‖‖((V i)°ₗ).adjoint y‖‖ₑ * ‖‖((U i)°ₗ).adjoint x‖‖ₑ =
      ∑ i ∈ s, ‖((V i)°ₗ).adjoint y‖ₑ * ‖((U i)°ₗ).adjoint x‖ₑ := by simp
  rw [← he]
  exact sum_enorm_mul_le (by
    simp only [enorm_norm]
    exact (ENNReal.sum_le_tsum s).trans (tsum_adjoint_sq_le hv y)) (by
    simp only [enorm_norm]
    exact (ENNReal.sum_le_tsum s).trans (tsum_adjoint_sq_le hu x))

theorem tsum_eTraceNorm_compression_le
    (hu : OrthogonalFamily 𝕜 A U) (hv : OrthogonalFamily 𝕜 B V) (T : E →L[𝕜] F) :
    ∑' i, eTraceNorm (((V i)°ₗ).adjoint ∘L T ∘L (U i)°ₗ) ≤ eTraceNorm T := by
  obtain ht | ht := lt_or_eq_of_le (le_top (a := eTraceNorm T))
  swap; · exact ht.symm ▸ le_top
  obtain ⟨κ, x, y, hn, hs⟩ := (IsTraceClass.toTC ht).exists_nuclear
  have hs' := (TC.valL 𝕜 E F).hasSum hs
  simp only [TC.valL_apply, TC.val_rankOne] at hs'
  calc
    _ ≤ ∑' i, ∑' j,
        eTraceNorm (((V i)°ₗ).adjoint ∘L rankOne 𝕜 (y j) (x j) ∘L (U i)°ₗ) := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      refine eTraceNorm_le_tsum fun a b => ?_
      exact (innerSL 𝕜 b).hasSum (((V i)°ₗ).adjoint.hasSum ((apply 𝕜 F (U i a)).hasSum hs'))
    _ ≤ ∑' j, ‖y j‖ₑ * ‖x j‖ₑ := by
      rw [ENNReal.tsum_comm]
      exact ENNReal.tsum_le_tsum fun j => tsum_eTraceNorm_rankOne_le hu hv _ _
    _ = _ := by
      erw [← IsTraceClass.ofReal_traceNorm ht, ← IsTraceClass.norm_toTC ht, ← hn.tsum_eq]
      rw [ENNReal.ofReal_tsum_of_nonneg (by intro; positivity) hn.summable]
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

theorem tsum_lt_top_iff (f : ι → ℝ≥0∞) :
    ∑' i, f i < ⊤ ↔ (∀ i, f i < ⊤) ∧ Summable (fun i => (f i).toReal) := by
  refine ⟨fun h => ⟨fun i => (ENNReal.le_tsum i).trans_lt h,
    ENNReal.summable_toReal h.ne⟩, fun ⟨h, hs⟩ => ?_⟩
  simpa only [ENNReal.ofReal_toReal (h _).ne] using hs.tsum_ofReal_lt_top

theorem hasSum_toReal {f : ι → ℝ≥0∞} (h : ∑' i, f i < ⊤) :
    HasSum (fun i => (f i).toReal) (∑' i, f i).toReal := by
  obtain ⟨h', hs⟩ := (tsum_lt_top_iff _).mp h
  rw [ENNReal.tsum_toReal_eq fun i => (h' i).ne]
  exact hs.hasSum

/-- A block decomposition of an operator (target blocks needn't be total). -/
structure Blocks (U : ∀ i, A i →ₗᵢ[𝕜] E) (V : ∀ i, B i →ₗᵢ[𝕜] F)
    (T : E →L[𝕜] F) (S : ∀ i, A i →L[𝕜] B i) : Prop where
  source : IsHilbertSum 𝕜 A U
  target : OrthogonalFamily 𝕜 B V
  eqn (i) (a) : T (U i a) = V i (S i a)

namespace Blocks

variable {T : E →L[𝕜] F} {S : ∀ i, A i →L[𝕜] B i} (h : Blocks U V T S)
include h

omit [CompleteSpace F] [∀ i, CompleteSpace (A i)] [∀ i, CompleteSpace (B i)] in
theorem comp (i : ι) : T ∘L (U i)°ₗ = (V i)°ₗ ∘L S i :=
  DFunLike.ext _ _ (h.eqn i)

omit [∀ i, CompleteSpace (A i)] in
theorem compression (i : ι) : ((V i)°ₗ).adjoint ∘L T ∘L (U i)°ₗ = S i := by
  rw [h.comp, ← comp_assoc, adjoint_isometry_comp, id_comp]

omit [CompleteSpace F] [∀ i, CompleteSpace (B i)] in
theorem hasSum_apply (x : E) :
    HasSum (fun i => V i (S i (((U i)°ₗ).adjoint x))) (T x) := by
  simp only [← h.eqn]
  exact T.hasSum (h.source.hasSum_adjoint _)

theorem eHsNorm_sq_eq : eHsNorm T ^ 2 = ∑' i, eHsNorm (S i) ^ 2 := by
  rw [eHsNorm_sq_columns h.source]
  simp only [h.comp, eHsNorm_isometry_comp]

theorem isHS_iff : IsHS T ↔ (∀ i, IsHS (S i)) ∧ Summable (fun i => hsNorm (S i) ^ 2) := by
  have hh := tsum_lt_top_iff (fun i => eHsNorm (S i) ^ 2)
  rw [← h.eHsNorm_sq_eq] at hh
  simpa [hsNorm, IsHS, ENNReal.pow_lt_top_iff, ENNReal.toReal_pow] using hh

theorem hasSum_hsNorm_sq (ht : IsHS T) :
    HasSum (fun i => hsNorm (S i) ^ 2) (hsNorm T ^ 2) := by
  simp only [hsNorm, ← ENNReal.toReal_pow, h.eHsNorm_sq_eq]
  exact hasSum_toReal (h.eHsNorm_sq_eq ▸ ENNReal.pow_lt_top ht)

theorem eTraceNorm_eq : eTraceNorm T = ∑' i, eTraceNorm (S i) := by
  refine le_antisymm ?_ ?_
  · calc
      _ ≤ ∑' i, eTraceNorm ((V i)°ₗ ∘L S i ∘L ((U i)°ₗ).adjoint) := by
        refine eTraceNorm_le_tsum fun x y => ?_
        exact (innerSL 𝕜 y).hasSum (h.hasSum_apply x)
      _ = _ := by simp only [eTraceNorm_isometry_comp, eTraceNorm_comp_adjoint_isometry]
  · simpa only [h.compression] using
      tsum_eTraceNorm_compression_le h.source.OrthogonalFamily h.target T

theorem isTraceClass_iff :
    IsTraceClass T ↔ (∀ i, IsTraceClass (S i)) ∧ Summable (fun i => traceNorm (S i)) := by
  rw [IsTraceClass, h.eTraceNorm_eq]
  apply tsum_lt_top_iff

theorem hasSum_traceNorm (ht : IsTraceClass T) :
    HasSum (fun i => traceNorm (S i)) (traceNorm T) := by
  rw [traceNorm, h.eTraceNorm_eq]
  exact hasSum_toReal (h.eTraceNorm_eq ▸ ht.eTraceNorm_lt_top)

end Blocks

theorem Blocks.hasSum_trace {T : E →L[𝕜] E} {S : ∀ i, A i →L[𝕜] A i}
    (h : Blocks U U T S) (ht : IsTraceClass T) :
    HasSum (fun i => trace (S i)) (trace T) := by
  simpa only [h.compression] using ht.hasSum_compression h.source

theorem Blocks.hasSum_tc {T : TC 𝕜 E F} {S : ∀ i, TC 𝕜 (A i) (B i)}
    (h : Blocks U V T.val (fun i => (S i).val)) :
    HasSum (fun i => TC.extend (U i) (V i) (S i)) T := by
  have hs : Summable (fun i => TC.extend (U i) (V i) (S i)) := by
    apply Summable.of_norm
    simpa using (h.isTraceClass_iff.mp T.isTraceClass).2
  suffices hh : ∑' i, TC.extend (U i) (V i) (S i) = T from hh ▸ hs.hasSum
  apply StrongerNorm.Space.ext
  ext x
  have he := (apply 𝕜 F x).hasSum ((TC.valL _ _ _).hasSum hs.hasSum)
  simp only [TC.valL_apply, TC.val_extend, apply_apply, comp_apply] at he
  exact he.unique (h.hasSum_apply x)

end OAI.NumberTheory.Langlands.Schatten
