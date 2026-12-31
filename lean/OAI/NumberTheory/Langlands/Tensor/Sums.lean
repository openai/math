module

public import OAI.NumberTheory.Langlands.HeightLocal
public import OAI.NumberTheory.Langlands.Tensor.Height

/-! # Heights: sums over places -/

noncomputable section

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Langlands

open _root_.NumberField

variable {K α β : Type} [Field K] [NumberField K] [Finite α] [Finite β]

@[simp] theorem height_zero : height (0 : α → K) = 0 := by simp [height]

theorem finite_support_height (t : α → K) :
    (Function.support fun v : Place K => v.weight * v.logF t).Finite :=
  (Place.finite_support_logF t).subset (Function.support_mul_subset_right _ _)

theorem height_outer {t : α → K} {u : β → K} (ht : t ≠ 0) (hu : u ≠ 0) :
    height (outer t u) = height t + height u := by
  simp only [height, fun v : Place K => v.logF_outer ht hu, mul_add]
  exact finsum_add_distrib (finite_support_height t) (finite_support_height u)

theorem height_tpow {t : α → K} (ht : t ≠ 0) (n) :
    height (tpow t n) = n * height t := by
  simp only [height, fun v : Place K => v.logF_tpow ht, mul_finsum, mul_left_comm]

theorem hasSum_height (t : α → K) :
    HasSum (fun v : Place K => v.weight * v.logF t) (height t) := by
  unfold height
  rw [finsum_eq_sum_of_support_subset _
    (s := (finite_support_height t).toFinset) (by simp)]
  exact hasSum_sum_of_ne_finset_zero (by simp [fun v : Place K => v.weight_pos.ne'])

theorem height_le {s : Finset (Place K)} {t : α → K}
    (h : ∀ v : Place K, v ∉ s → v.logF t ≤ 0) :
    height t ≤ ∑ v ∈ s, v.weight * v.logF t := by
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib]
  exact sum_le_hasSum s
    (fun v hv => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (h v hv)))
    (hasSum_height t).neg

theorem height_le_arch {s : Finset (FinPlace K)} {t : α → K}
    (h : ∀ v : FinPlace K, v ∉ s → v.toPlace.logF t ≤ 0) :
    height t ≤ (∑ v ∈ s, v.toPlace.weight * v.toPlace.logF t) +
      ∑ v : InfinitePlace K, v.toPlace.weight * v.toPlace.logF t := by
  classical
  let i : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.finite_inj.mp⟩
  let j : InfinitePlace K ↪ Place K := ⟨_, fun _ _ => Place.infinite_inj.mp⟩
  refine (height_le (s := s.map i ∪ Finset.univ.map j) ?_).trans ?_
  · rintro (v | v) hv
    · exact h v (fun he => hv (Finset.mem_union_left _ (Finset.mem_map_of_mem i he)))
    · exact (hv (Finset.mem_union_right _ (Finset.mem_map_of_mem j (Finset.mem_univ v)))).elim
  · rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]; exact le_rfl
    simp [Finset.disjoint_left,i,j]

end OAI.NumberTheory.Langlands.Tensor
