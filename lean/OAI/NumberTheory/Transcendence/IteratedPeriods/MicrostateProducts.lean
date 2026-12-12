module

public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.FiniteTensor
import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Convexity

/-!
# Regrouping scalar tensors of microstates

Scalar tensors can be reindexed or regrouped along sums, products, and
fibers. The product metric controls distances to the tensor image and
makes this image closed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Schanuel Microstates

/-- The two coordinates of an edge in the ladder, with the larger degree first. -/
def ladderEdgePair [StateSpace.Facts] {d : Microstates} {n : ℕ}
    (x : Fin (n+1) → d.Pad Unit) (i : Fin n) : d.Pad (Fin 2) :=
  d.tensorScalars ![x i.succ, x i.castSucc]

variable {d : Microstates} [StateSpace.Facts]
variable {ι κ : Type}

section

variable [Finite ι]

lemma reindex_tensorScalars [Finite κ] (e : ι ≃ κ) (x : ι → d.Pad Unit) :
    d.reindex e (d.tensorScalars x) = d.tensorScalars fun j => x (e.symm j) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply d.address_injective
  rw [address_reindex, address_tensorScalars, address_tensorScalars, ← e.prod_comp]
  simp only [e.symm_apply_apply]

lemma tensorScalars_sum [Finite κ] (x : ι ⊕ κ → d.Pad Unit) :
    d.tensorScalars x = d.tensor (d.tensorScalars fun i => x (.inl i))
      (d.tensorScalars fun j => x (.inr j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply d.address_injective
  rw [address_tensorScalars, Fintype.prod_sum_type, address_tensor,
    address_tensorScalars, address_tensorScalars]

lemma tensorScalars_prod [Finite κ] (x : ι × κ → d.Pad Unit) :
    d.tensorScalars x = d.tensorRows fun i => d.tensorScalars fun j => x (i,j) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply d.address_injective
  simp only [address_tensorScalars, Fintype.prod_prod_type, address_tensorRows]

lemma tensorScalars_sigma {κ : ι → Type} [∀ i, Finite (κ i)] (x : Sigma κ → d.Pad Unit) :
    d.tensorScalars x = d.tensorFamily fun i => d.tensorScalars fun j => x ⟨i,j⟩ := by
  let := Fintype.ofFinite ι
  let famFt (i) := Fintype.ofFinite (κ i)
  apply d.address_injective
  simp only [address_tensorScalars, Fintype.prod_sigma, address_tensorFamily]

lemma tensorScalars_fiber [Finite κ] (x : ι → d.Pad Unit) (f : ι → κ) :
    d.tensorScalars x =
    d.reindex (Equiv.sigmaFiberEquiv f)
      (d.tensorFamily fun j => d.tensorScalars fun i : {i // f i = j} => x i) := by
  rw [← d.reindex_symm (Equiv.sigmaFiberEquiv f).symm (d.tensorScalars x),
    reindex_tensorScalars (Equiv.sigmaFiberEquiv f).symm, tensorScalars_sigma]
  rfl

end

section Metric

variable {ι : Type}

lemma isClosed_range_tensorScalars [Fintype ι] :
    IsClosed (Set.range (d.tensorScalars (α := ι))) := by
  have h : Isometry fun x : PiLp 2 (fun _ : ι => d.Pad Unit) => d.tensorScalars x.ofLp := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [PiLp.dist_eq_sum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← d.sq_tensorScalars, ← Real.sqrt_eq_rpow, Real.sqrt_sq dist_nonneg]
  rw [← (WithLp.ofLp_surjective 2).range_comp]
  exact h.isClosedEmbedding.isClosed_range

variable [Fintype ι]

lemma dist_tensorFamily_le {κ : ι → Type} [∀ i, Finite (κ i)] (x y : ∀ i, d.Pad (κ i)) :
    dist (d.tensorFamily x) (d.tensorFamily y) ≤ ∑ i, dist (x i) (y i) := by
  rw [← sq_le_sq₀ dist_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg), d.sq_tensorFamily]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => dist_nonneg

lemma dist_le_tensorFamily {κ : ι → Type} [∀ i, Finite (κ i)] (x y : ∀ i, d.Pad (κ i)) (i : ι) :
    dist (x i) (y i) ≤ dist (d.tensorFamily x) (d.tensorFamily y) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, d.sq_tensorFamily]
  exact Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma dist_le_tensorScalars (x y : ι → d.Pad Unit) (i : ι) :
    dist (x i) (y i) ≤ dist (d.tensorScalars x) (d.tensorScalars y) := by
  rw [tensorScalars, tensorScalars, d.dist_reindex]; exact dist_le_tensorFamily x y i

end Metric

end OAI.NumberTheory.Transcendence.IteratedPeriods
