module

public import OAI.NumberTheory.ShaFiniteness.Jets.Toeplitz
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank control by factorizations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open Module Jet
open scoped Matrix

variable {K R ι κ ν : Type*} [Field K] [CommRing R] {m k : ℕ}

/-- Factors through dimension at most `m`. -/
def Thin (m : ℕ) (M : Matrix ι κ R) : Prop :=
  ∃ n ≤ m, ∃ (A : Matrix ι (Fin n) R) (B : Matrix (Fin n) κ R), M = A * B

lemma Thin.left [Fintype ι] {M : Matrix ι κ R} (h : Thin m M) (N : Matrix ν ι R) :
    Thin m (N * M) := by
  obtain ⟨n,hn,A,B,rfl⟩ := h
  exact ⟨n,hn,N*A,B,(Matrix.mul_assoc ..).symm⟩

lemma Thin.right [Fintype κ] {M : Matrix ι κ R} (h : Thin m M) (N : Matrix κ ν R) :
    Thin m (M * N) := by
  obtain ⟨n,hn,A,B,rfl⟩ := h
  exact ⟨n,hn,A,B*N,Matrix.mul_assoc ..⟩

lemma Thin.rank [Fintype κ] {M : Matrix ι κ K} (h : Thin m M) : M.rank ≤ m := by
  obtain ⟨n,hn,A,B,rfl⟩ := h
  exact (Matrix.rank_mul_le_left A B).trans <| (Matrix.rank_le_card_width A).trans (by simpa)

lemma Thin.flat_rank [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (Jet k K)}
    (h : Thin m M) : (flat M).rank ≤ m * k := by
  obtain ⟨n,hn,A,B,rfl⟩ := h
  rw [flat_eq, flatten_mul]
  exact (Matrix.rank_mul_le_left ..).trans <| (Matrix.rank_le_card_width _).trans (by
    simpa using Nat.mul_le_mul_right k hn)

variable [Algebra K R] [Fintype κ]
variable {V : Type*} [AddCommGroup V] [Module K V]

lemma thin_of_kernel (M : Matrix ι κ R) (s : V →ₗ[K] (κ → K))
    (hs : Function.Injective s) (hm : Fintype.card κ ≤ m + finrank K V)
    (h : ∀ v, M *ᵥ (algebraMap K R ∘ s v) = 0) :
    Thin m M := by
  classical
  let L : (κ → K) →ₗ[K] (ι → R) :=
    (M.mulVecLin.restrictScalars K).comp
      (LinearMap.compLeft (Algebra.linearMap K R) κ)
  have hk : LinearMap.range s ≤ LinearMap.ker L := by rintro _ ⟨v, rfl⟩; exact h v
  have hr := L.finrank_range_add_finrank_ker
  have hd := Submodule.finrank_mono hk
  rw [LinearMap.finrank_range_of_inj hs] at hd
  rw [finrank_fintype_fun_eq_card] at hr
  refine ⟨finrank K (LinearMap.range L), by omega, ?_⟩
  let b := finBasis K (LinearMap.range L)
  have hh (j) : M.col j ∈ LinearMap.range L := by
    refine ⟨Pi.single j 1, ?_⟩
    change M *ᵥ (algebraMap K R ∘ Pi.single j 1) = _
    rw [show algebraMap K R ∘ Pi.single j 1 = Pi.single j 1 by
      ext; simp [Pi.single_apply]]
    simp [Matrix.mulVec_single]
  refine ⟨Matrix.of (fun i t => (b t).val i),
    Matrix.of (fun t j => algebraMap K R (b.repr ⟨_,hh j⟩ t)), ?_⟩
  ext i j
  have he := congrArg (·.val i) (b.sum_repr ⟨_,hh j⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Algebra.smul_def] at he
  rw [Matrix.mul_apply]
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end OAI.NumberTheory.ShaFiniteness.Jets
