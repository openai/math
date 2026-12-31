module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs

/-!
# Decomposing tensors into single-leg and cross parts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped PTensor

namespace Tens

open Analysis.Langlands

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma hom_ext_mul {f g : Tens n E →L[ℝ] F}
    (h : ∀ (i j : Fin n), i ≤ j → ∀ x y : E,
      f (PSquare.mul ℝ (Legs.single ℝ i x) (Legs.single ℝ j y)) =
      g (PSquare.mul ℝ (Legs.single ℝ i x) (Legs.single ℝ j y))) :
    f = g := by
  apply PSquare.ext
  intro x y
  rw [← Legs.sum_single ℝ x, ← Legs.sum_single ℝ y]
  rw [map_sum (PSquare.mul ℝ), sum_apply]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases le_total i j with hij | hji
  · exact h i j hij _ _
  · rw [PSquare.mul_comm]
    exact h j i hji _ _

lemma hom_ext {f g : Tens n E →L[ℝ] F}
    (hs : ∀ i (x : PSquare ℝ E), f (single i x) = g (single i x))
    (hp : ∀ p : PairIdx n, ∀ x, f (pair p.i p.j x) = g (pair p.i p.j x)) : f = g := by
  apply hom_ext_mul
  intro i j hij x y
  rcases lt_or_eq_of_le hij with h | rfl
  · rw [← pair_tmul]
    exact hp ⟨i, j, h⟩ _
  · rw [← single_mul]
    exact hs i _

lemma proj_single (i j : Fin n) (x : PSquare ℝ E) :
    proj i (single j x) = if i = j then x else 0 := by
  split
  · rename_i h
    subst j
    induction x with
    | closed => exact isClosed_eq (by fun_prop) continuous_id'
    | mul => simp [single_mul, proj_mul, Legs.single_apply]
    | add => simp_all
  · rename_i h
    induction x with
    | closed => exact isClosed_eq (by fun_prop) continuous_const
    | mul => simp [single_mul, proj_mul, Legs.single_apply, h]
    | add => simp_all

lemma proj_pair (i : Fin n) (p : PairIdx n) (x : E ⊗π[ℝ] E) :
    proj i (pair p.i p.j x) = 0 := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | tmul =>
    by_cases h : i = p.i <;> simp [pair_tmul, proj_mul, Legs.single_apply, h, p.ne]
  | add => simp_all

lemma cross_single (p : PairIdx n) (i : Fin n) (x : PSquare ℝ E) :
    cross p.i p.j (single i x) = 0 := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | mul =>
    by_cases h : p.i = i
    · subst i
      simp [single_mul, cross_mul, Legs.single_apply, p.ne.symm]
    · simp [single_mul, cross_mul, Legs.single_apply, h]
  | add => simp_all

lemma cross_pair (p q : PairIdx n) (x : E ⊗π[ℝ] E) :
    cross p.i p.j (pair q.i q.j x) = if p = q then x else 0 := by
  split
  · subst q
    induction x with
    | closed => exact isClosed_eq (by fun_prop) continuous_id'
    | tmul => simp [pair_tmul, cross_mul, Legs.single_apply, p.ne]
    | add => simp_all
  · rename_i h
    induction x with
    | closed => exact isClosed_eq (by fun_prop) continuous_const
    | tmul =>
      rw [pair_tmul, cross_mul]
      refine add_eq_zero_iff_eq_neg.mpr ?_
      trans (0 : E ⊗π[ℝ] E)
      · by_cases hi : p.i = q.i
        · have hj : p.j ≠ q.j := fun hj => h (PairIdx.ext hi hj)
          simp [Legs.single_apply, hj]
        · simp [Legs.single_apply, hi]
      · by_cases hi : p.i = q.j
        · have hj : p.j ≠ q.i := by have := p.lt; have := q.lt; omega
          simp [Legs.single_apply, hj]
        · simp [Legs.single_apply, hi]
    | add => simp_all

/-- Expansion in single-leg and cross summands. -/
lemma decomp (x : Tens n E) :
    ∑ i, single i (proj i x) +
      ∑ p : PairIdx n, pair p.i p.j (cross p.i p.j x) = x := by
  have h : (∑ i, single i ∘L proj i) + (∑ p : PairIdx n, pair p.i p.j ∘L cross p.i p.j) =
      ContinuousLinearMap.id ℝ (Tens n E) := by
    apply hom_ext
    · intro i y
      simp [sum_apply, proj_single, cross_single, apply_ite]
    · intro p y
      simp [sum_apply, proj_pair, cross_pair, apply_ite]
  simpa [sum_apply] using DFunLike.congr_fun h x

end Tens

end OAI.NumberTheory.Langlands.HeckeLFunctions
