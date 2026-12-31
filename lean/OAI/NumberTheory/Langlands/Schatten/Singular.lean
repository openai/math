module

public import OAI.NumberTheory.Langlands.Schatten.Compact
public import OAI.NumberTheory.Langlands.HilbertBasis
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Singular bases and the trace norm -/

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

open Module.End

private theorem exists_basis_subspaces (M : 𝕜 → Submodule 𝕜 E)
    (hc : ∀ a, IsClosed (M a : Set E))
    (ho : OrthogonalFamily 𝕜 (fun a => M a) (fun a => (M a).subtypeₗᵢ))
    (ht : (⨆ a, M a)ᗮ = ⊥) :
    ∃ (κ : Type (max u v)) (b : HilbertBasis κ 𝕜 E) (a : κ → 𝕜), ∀ i, b i ∈ M (a i) := by
  have : ∀ a, CompleteSpace (M a) := fun a => (hc a).completeSpace_coe
  have h := IsHilbertSum.mkInternal M ho (by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← eq_top_iff, Submodule.orthogonal_eq_top_iff, ht])
  refine ⟨_, h.hilbertBasis (fun a => basis 𝕜 _), Sigma.fst, fun i => ?_⟩
  rw [IsHilbertSum.hilbertBasis_apply]
  exact (basis 𝕜 (M i.1) i.2).property


theorem exists_eigen_basis {T : E →L[𝕜] E} (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (κ : Type (max u v)) (b : HilbertBasis κ 𝕜 E) (a : κ → 𝕜), ∀ i, T (b i) = a i • b i := by
  obtain ⟨κ, b, a, h⟩ := exists_basis_subspaces (eigenspace T.toLinearMap)
    T.isClosed_eigenspace hs.orthogonalFamily_eigenspaces
    (orthogonalComplement_iSup_eigenspaces_eq_bot hc hs)
  exact ⟨κ, b, a, fun i => mem_eigenspace_iff.mp (h i)⟩

/-- A right singular basis, i.e. orthonormal basis mapped to pairwise orthogonal
vectors (including possible zeros). -/
def Singular (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) : Prop :=
  Pairwise fun i j => inner 𝕜 (T (b i)) (T (b j)) = 0

variable {T : E →L[𝕜] F} {b : HilbertBasis ι 𝕜 E}

theorem singular_iff : Singular T b ↔
    ∀ i, T.adjoint (T (b i)) = (‖T (b i)‖ : 𝕜) ^ 2 • b i := by
  classical
  constructor
  · intro h i
    apply b.ext_inner
    intro j
    rw [adjoint_inner_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with hij
    · rw [hij, inner_self_eq_norm_sq_to_K, mul_one]
    · rw [h hij, mul_zero]
  · intro h i j hij
    rw [← adjoint_inner_right, h, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero]

theorem exists_singular (h : IsCompactOperator T) :
    ∃ (κ : Type (max u v)) (b : HilbertBasis κ 𝕜 E), Singular T b := by
  have hc : IsCompactOperator (T.adjoint ∘L T) := h.clm_comp _
  have hs : (T.adjoint ∘L T).IsSymmetric := by
    intro x y
    exact (adjoint_inner_left T _ _).trans (adjoint_inner_right T _ _).symm
  obtain ⟨κ, b, a, ha⟩ := exists_eigen_basis hc hs
  simp only [comp_apply] at ha
  refine ⟨κ, b, fun {i j} hij => ?_⟩
  beta_reduce
  rw [← adjoint_inner_right, ha, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero]

section

omit [CompleteSpace E] [CompleteSpace F]

open InnerProductSpace

/-- Weakly convergent series bound for the trace norm. -/
theorem eTraceNorm_le_tsum {S : ι → E →L[𝕜] F}
    (h : ∀ x y, HasSum (fun i => inner 𝕜 y (S i x)) (inner 𝕜 y (T x))) :
    eTraceNorm T ≤ ∑' i, eTraceNorm (S i) := by
  refine eTraceNorm_le_iff.mpr fun n x hx y hy => ?_
  rw [← tsum_fintype (L := .unconditional _)]
  refine le_trans (b := ∑' j, ∑' i, ‖inner 𝕜 (y j) (S i (x j))‖ₑ) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← (h (x j) (y j)).tsum_eq]
    exact enorm_tsum_le_tsum_enorm
  · rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum fun i => hx.tsum_le_eTraceNorm hy _

theorem hasSum_rankOne_apply (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => rankOne 𝕜 (T (b i)) (b i) x) (T x) :=
  (T.hasSum (b.hasSum_repr x)).congr_fun fun i => by
    rw [rankOne_apply, map_smul, HilbertBasis.repr_apply_apply]

theorem eTraceNorm_le (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    eTraceNorm T ≤ ∑' i, ‖T (b i)‖ₑ := by
  have h := eTraceNorm_le_tsum fun x y =>
    (innerSL 𝕜 y).hasSum (hasSum_rankOne_apply T b x)
  simpa [b.orthonormal.enorm_eq_one] using h

/-- When outputs are orthogonal, their norms themselves sum below the trace norm. -/
theorem Bessel.tsum_le_of_orthogonal {x : ι → E} (hx : Bessel 𝕜 x)
    (h : Pairwise fun i j => inner 𝕜 (T (x i)) (T (x j)) = 0) :
    ∑' i, ‖T (x i)‖ₑ ≤ eTraceNorm T := by
  let s := {i | T (x i) ≠ 0}
  let y (i : s) := (‖T (x i)‖ : 𝕜)⁻¹ • T (x i)
  have hn (i : s) := norm_ne_zero_iff.mpr i.property
  have hy : Orthonormal 𝕜 y := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp [y, norm_smul, hn i]
    · dsimp only [y]
      rw [inner_smul_left, inner_smul_right, h (Subtype.val_injective.ne hij), mul_zero, mul_zero]
  rw [← tsum_subtype_eq_of_support_subset (s := s) (by simp [Function.support, s])]
  refine le_trans (tsum_congr ?_).le
    ((hx.comp Subtype.val_injective).tsum_le_eTraceNorm hy.bessel T)
  intro i
  have hi : T (x i) = (‖T (x i)‖ : 𝕜) • y i :=
    (smul_inv_smul₀ (by exact_mod_cast hn i) _).symm
  simp only [Function.comp_apply]
  rw [hi, enorm_smul, inner_smul_right, enorm_mul, enorm_inner_self, hy.enorm_eq_one, one_pow]

namespace Singular

/-- Sum of singular values, in a singular basis. -/
theorem eTraceNorm_eq (h : Singular T b) : eTraceNorm T = ∑' i, ‖T (b i)‖ₑ :=
  le_antisymm (eTraceNorm_le T b) (b.orthonormal.bessel.tsum_le_of_orthogonal h)

theorem traceNorm_eq (h : Singular T b) : traceNorm T = ∑' i, ‖T (b i)‖ := by
  rw [traceNorm, h.eTraceNorm_eq, ENNReal.tsum_toReal_eq (fun _ => enorm_ne_top)]
  simp

theorem isTraceClass_iff (h : Singular T b) :
    IsTraceClass T ↔ Summable (fun i => ‖T (b i)‖) := by
  rw [IsTraceClass, h.eTraceNorm_eq]
  constructor
  · intro h'
    simpa using ENNReal.summable_toReal h'.ne
  · intro h'
    simpa using h'.tsum_ofReal_lt_top

theorem hasSum (h : Singular T b) (ht : IsTraceClass T) :
    HasSum (fun i => ‖T (b i)‖) (traceNorm T) := by
  rw [h.traceNorm_eq]
  exact (h.isTraceClass_iff.mp ht).hasSum

end Singular

end

namespace TC

omit [CompleteSpace E] [CompleteSpace F] in
theorem hasSum_of_val {S : ι → TC 𝕜 E F} {A : TC 𝕜 E F}
    (hs : Summable S) (h : HasSum (fun i => (S i).val) A.val) : HasSum S A := by
  have h' := (valL 𝕜 E F).hasSum hs.hasSum
  simp only [valL_apply] at h'
  exact StrongerNorm.Space.ext (h'.unique h) ▸ hs.hasSum

/-- Every trace-class operator admits a nuclear expansion with sharp cost. -/
theorem exists_nuclear (T : TC 𝕜 E F) :
    ∃ (κ : Type (max u v)) (x : κ → E) (y : κ → F),
      HasSum (fun i => ‖y i‖ * ‖x i‖) ‖T‖ ∧
      HasSum (fun i => rankOne 𝕜 (y i) (x i)) T := by
  obtain ⟨κ, b, h⟩ := exists_singular T.isTraceClass.isCompactOperator
  have hh := h.hasSum T.isTraceClass
  refine ⟨κ, b, fun i => T.val (b i), by simpa [b.orthonormal.norm_eq_one] using hh,
    hasSum_of_val (Summable.of_norm ?_) ?_⟩
  · simpa [b.orthonormal.norm_eq_one] using hh.summable
  · simp only [val_rankOne]
    exact T.isTraceClass.isHS.hasSum_rankOne b

theorem induction_on {P : TC 𝕜 E F → Prop} (T : TC 𝕜 E F)
    (rank_one : ∀ y x, P (rankOne 𝕜 y x))
    (add : ∀ A B, P A → P B → P (A + B)) (closed : IsClosed {T | P T}) : P T := by
  have h0 : P 0 := by simpa using rank_one 0 0
  obtain ⟨κ, x, y, _, h⟩ := T.exists_nuclear
  exact closed.mem_of_tendsto h (Filter.Eventually.of_forall fun s =>
    Finset.sum_induction _ P add h0 fun _ _ => rank_one _ _)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A]

theorem ext_clm {f g : TC 𝕜 E F →L[𝕜] A}
    (h : ∀ y x, f (rankOne 𝕜 y x) = g (rankOne 𝕜 y x)) : f = g := by
  ext T
  exact induction_on T h (fun S T hS hT => by rw [map_add, map_add, hS, hT])
    (isClosed_eq f.continuous g.continuous)

theorem norm_clm_le (f : TC 𝕜 E F →L[𝕜] A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y x, ‖f (rankOne 𝕜 y x)‖ ≤ C * (‖y‖ * ‖x‖)) : ‖f‖ ≤ C := by
  refine f.opNorm_le_bound hC fun T => ?_
  obtain ⟨κ, x, y, hn, hs⟩ := T.exists_nuclear
  exact (f.hasSum hs).norm_le_of_bounded (hn.mul_left C) (fun i => h _ _)

end TC

end OAI.NumberTheory.Langlands.Schatten
