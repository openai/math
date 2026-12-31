module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # More on orthonormal bases and Hilbert sums -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type*}

namespace OAI.NumberTheory.Langlands.HilbertBasis
open _root_.HilbertBasis
open Langlands

theorem ext_inner (b : HilbertBasis ι 𝕜 E) {x y : E} (h : ∀ i, inner 𝕜 (b i) x = inner 𝕜 (b i) y) :
    x = y := by
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, h]

theorem total_inner (b : HilbertBasis ι 𝕜 E) (x : E)
    (h : ∀ i, inner 𝕜 (b i) x = 0) : x = 0 :=
  b.ext_inner fun i => by rw [h, inner_zero_right]

theorem ext_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (b : HilbertBasis ι 𝕜 E) {S T : E →L[𝕜] F} (h : ∀ i, S (b i) = T (b i)) : S = T := by
  ext x
  exact (S.hasSum (b.hasSum_repr x)).unique ((T.hasSum (b.hasSum_repr x)).congr_fun
    fun i => by rw [map_smul, map_smul, h])

variable [CompleteSpace E] {v : ι → E}

/-- A basis constructor using inner products for totality. -/
def mkTotal (ho : Orthonormal 𝕜 v) (ht : ∀ x, (∀ i, inner 𝕜 (v i) x = 0) → x = 0) :
    HilbertBasis ι 𝕜 E :=
  HilbertBasis.mkOfOrthogonalEqBot ho (eq_bot_iff.mpr fun {x} hx =>
    show x = 0 from ht x fun i =>
      (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩))

@[simp] theorem coe_mkTotal (ho : Orthonormal 𝕜 v) (ht) : ⇑(mkTotal ho ht) = v := HilbertBasis.coe_mkOfOrthogonalEqBot _ _

variable {κ : Type*}

/-- Reindex a Hilbert basis. -/
def reindex (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) : HilbertBasis κ 𝕜 E :=
  mkTotal (b.orthonormal.comp _ e.symm.injective) fun x h =>
    b.total_inner x fun i => by simpa using h (e i)

@[simp] theorem reindex_apply (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) (j : κ) :
    b.reindex e j = b (e.symm j) := by simp [reindex]

end OAI.NumberTheory.Langlands.HilbertBasis

namespace OAI.NumberTheory.Langlands.IsHilbertSum
open _root_.IsHilbertSum
open Langlands

variable [CompleteSpace E] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace 𝕜 (G i)]
  {V : ∀ i, G i →ₗᵢ[𝕜] E}
  (hV : IsHilbertSum 𝕜 G V)

include hV

theorem inner_coord (x : E) (i : ι) (y : G i) :
    inner 𝕜 y (hV.linearIsometryEquiv x i) = inner 𝕜 (V i y) x := by
  classical
  rw [← hV.linearIsometryEquiv_symm_apply_single,
    LinearIsometryEquiv.inner_map_eq_flip, lp.inner_single_left]
  rfl

theorem ext_inner {x y : E} (h : ∀ (i : ι) (z : G i), inner 𝕜 (V i z) x = inner 𝕜 (V i z) y) :
    x = y := by
  apply hV.linearIsometryEquiv.injective
  ext i
  exact ext_inner_left 𝕜 fun z => by rw [hV.inner_coord, hV.inner_coord, h]

theorem hasSum_coord (x : E) : HasSum (fun i => V i (hV.linearIsometryEquiv x i)) x := by
  simpa only [LinearIsometryEquiv.symm_apply_apply]
    using hV.hasSum_linearIsometryEquiv_symm (hV.linearIsometryEquiv x)

theorem ext_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {S T : E →L[𝕜] F}
    (h : ∀ (i : ι) (y : G i), S (V i y) = T (V i y)) : S = T := by
  ext x
  exact (S.hasSum (hV.hasSum_coord x)).unique ((T.hasSum (hV.hasSum_coord x)).congr_fun
    fun _ => h _ _)

variable {κ : ι → Type*}

/-- Concatenate orthonormal bases. -/
def hilbertBasis (b : ∀ i, HilbertBasis (κ i) 𝕜 (G i)) : HilbertBasis (Σ i, κ i) 𝕜 E :=
  HilbertBasis.mkTotal
    (hV.OrthogonalFamily.orthonormal_sigma_orthonormal fun i => (b i).orthonormal) (by
      intro x hx
      apply hV.linearIsometryEquiv.injective
      rw [map_zero]
      ext i
      refine (b i).total_inner _ fun j => ?_
      rw [hV.inner_coord]
      exact hx ⟨i, j⟩)

@[simp] theorem hilbertBasis_apply (b : ∀ i, HilbertBasis (κ i) 𝕜 (G i)) (p : Σ i, κ i) :
    hV.hilbertBasis b p = V p.1 (b p.1 p.2) := by
  rw [hilbertBasis, HilbertBasis.coe_mkTotal]

variable [∀ i, CompleteSpace (G i)]

theorem coord_eq_adjoint (x : E) (i : ι) :
    hV.linearIsometryEquiv x i = (V i).toContinuousLinearMap.adjoint x :=
  ext_inner_left 𝕜 fun y => by
    rw [hV.inner_coord, adjoint_inner_right]
    rfl

theorem hasSum_adjoint (x : E) :
    HasSum (fun i => V i ((V i).toContinuousLinearMap.adjoint x)) x := by
  simpa only [hV.coord_eq_adjoint] using hV.hasSum_coord x

end OAI.NumberTheory.Langlands.IsHilbertSum
