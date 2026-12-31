module

public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith

/-! # Support functions of finite sets in real inner product spaces -/

public section

open scoped RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s t : Finset E} {u x : E}

theorem suppFun_of_nonempty (hs : s.Nonempty) (u : E) :
    suppFun s u = s.sup' hs (fun x => ⟪u, x⟫) := dite_eq_left hs

@[simp] theorem suppFun_empty (u : E) : suppFun ∅ u = 0 := dite_eq_right (by simp)

@[simp] theorem suppFun_singleton (x u : E) : suppFun {x} u = ⟪u, x⟫ := by
  simp [suppFun]

theorem suppFun_le {r : ℝ} (hs : s.Nonempty) (h : ∀ x ∈ s, ⟪u, x⟫ ≤ r) :
    suppFun s u ≤ r := by
  rw [suppFun_of_nonempty hs]
  exact Finset.sup'_le hs _ h

theorem le_suppFun (hx : x ∈ s) (u : E) : ⟪u, x⟫ ≤ suppFun s u := by
  rw [suppFun_of_nonempty ⟨_,hx⟩]
  exact Finset.le_sup' _ hx

theorem suppFun_mono (hs : s.Nonempty) (h : s ⊆ t) (u : E) :
    suppFun s u ≤ suppFun t u :=
  suppFun_le hs fun _ hx => le_suppFun (h hx) u

theorem suppFun_attain (hs : s.Nonempty) (u : E) : ∃ x ∈ s, suppFun s u = ⟪u, x⟫ := by
  rw [suppFun_of_nonempty hs]
  exact Finset.exists_mem_eq_sup' hs _

theorem suppFun_smul (s : Finset E) {a : ℝ} (ha : 0 ≤ a) (u : E) :
    suppFun s (a • u) = a * suppFun s u := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  apply le_antisymm
  · refine suppFun_le hs fun x hx => ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_suppFun hx u) ha
  · obtain ⟨x,hx,e⟩ := suppFun_attain hs u
    rw [e, ← real_inner_smul_left]
    exact le_suppFun hx _

@[simp] theorem suppFun_zero (s : Finset E) : suppFun s 0 = 0 := by
  simpa using suppFun_smul s (le_refl 0) 0

section Ops

variable [DecidableEq E]

theorem suppFun_insert (hs : s.Nonempty) (x u : E) :
    suppFun (insert x s) u = max ⟪u, x⟫ (suppFun s u) := by
  rw [suppFun_of_nonempty (Finset.insert_nonempty _ _), Finset.sup'_insert hs,
    suppFun_of_nonempty hs]

theorem suppFun_pair (x y u : E) :
    suppFun {x,y} u = max ⟪u, x⟫ ⟪u, y⟫ := by
  rw [suppFun_insert (Finset.singleton_nonempty _), suppFun_singleton]

theorem suppFun_union (hs : s.Nonempty) (ht : t.Nonempty) (u : E) :
    suppFun (s ∪ t) u = max (suppFun s u) (suppFun t u) := by
  rw [suppFun_of_nonempty (hs.mono Finset.subset_union_left), Finset.sup'_union hs ht,
    suppFun_of_nonempty hs, suppFun_of_nonempty ht]

theorem suppFun_add (hs : s.Nonempty) (ht : t.Nonempty) (u : E) :
    suppFun (s + t) u = suppFun s u + suppFun t u := by
  apply le_antisymm
  · refine suppFun_le (hs.add ht) fun z hz => ?_
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (le_suppFun hx _) (le_suppFun hy _)
  · obtain ⟨x,hx,ex⟩ := suppFun_attain hs u
    obtain ⟨y,hy,ey⟩ := suppFun_attain ht u
    rw [ex, ey, ← inner_add_right]
    exact le_suppFun (Finset.add_mem_add hx hy) _

theorem suppFun_image_smul (s : Finset E) {a : ℝ} (ha : 0 ≤ a) (u : E) :
    suppFun (s.image (a • ·)) u = a * suppFun s u := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [← suppFun_smul s ha, suppFun_of_nonempty (hs.image _), Finset.sup'_image,
    suppFun_of_nonempty hs]
  simp only [Function.comp_def, real_inner_smul_left, inner_smul_right]

theorem suppFun_neg (s : Finset E) (u : E) :
    suppFun (-s) u = suppFun s (-u) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  change suppFun (s.image _) _ = _
  rw [suppFun_of_nonempty (hs.image _), Finset.sup'_image, suppFun_of_nonempty hs]
  simp only [Function.comp_def, inner_neg_right, inner_neg_left]

end Ops

theorem continuous_suppFun (s : Finset E) : Continuous (suppFun s) := by
  unfold suppFun
  split
  · fun_prop
  · exact continuous_const

theorem abs_suppFun_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ s, ‖x‖ ≤ r) (u : E) :
    |suppFun s u| ≤ ‖u‖ * r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [suppFun_empty, abs_zero]
    exact mul_nonneg (norm_nonneg _) hr
  obtain ⟨x,hx,e⟩ := suppFun_attain hs u
  rw [e]
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg _))

/-- The difference body of a triangle is the sum of its three (oriented)
edge segments. -/
theorem suppFun_triple [DecidableEq E] (x y z u : E) :
    suppFun {x,y,z} u + suppFun (-{x,y,z}) u =
      suppFun {0,x-y} u + suppFun {0,y-z} u + suppFun {0,z-x} u := by
  rw [suppFun_neg]
  simp only [suppFun_insert (show ({y,z} : Finset E).Nonempty from Finset.insert_nonempty ..),
    suppFun_pair, inner_zero_right, inner_sub_right, inner_neg_left]
  grind

end OAI.NumberTheory.Langlands.Tensor
