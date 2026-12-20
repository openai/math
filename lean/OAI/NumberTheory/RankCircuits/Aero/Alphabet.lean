module

public import OAI.NumberTheory.RankCircuits.Aero.Newton
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Integral unit-separated alphabets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial

variable [IsAlgClosed K]

private lemma freshUnit (hv : IsNonarchimedean v) (s : Finset α)
    (x : α → K) (hx : ∀ i ∈ s, v (x i) ≤ 1) :
    ∃ y, v y ≤ 1 ∧ ∀ i ∈ s, v (y-x i) = 1 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp,by simp⟩
  have hd : 0 < ((∏ i ∈ s, (Polynomial.X - C (x i))) - C 1).natDegree := by
    rw [natDegree_sub_C,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simpa [natDegree_X_sub_C] using hs.card_pos
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
  simp only [IsRoot.def, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at h
  have h1 : ∏ i ∈ s, v (y-x i) = 1 := by rw [← map_prod,h,map_one]
  have hy : v y ≤ 1 := by
    by_contra! hy
    have e (i) (hi : i ∈ s) : v (y-x i) = v y := by
      have lt : v (-x i) < v y := by simpa using (hx i hi).trans_lt hy
      rw [sub_eq_add_neg,hv.add_eq_max_of_ne v.map_neg lt.ne',max_eq_left lt.le]
    rw [Finset.prod_congr rfl e,Finset.prod_const] at h1
    exact (one_lt_pow₀ hy hs.card_pos.ne').ne' h1

  have hu (i) (hi : i ∈ s) : v (y-x i) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (hv ..).trans (max_le hy (by simpa using hx i hi))
  refine ⟨y,hy,fun i hi => le_antisymm (hu i hi) ?_⟩
  rw [← h1, ← Finset.mul_prod_erase _ _ hi]
  exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _)
    (fun _ hj => hu _ (Finset.mem_of_mem_erase hj)))

lemma UnitCode.exists_code (hv : IsNonarchimedean v) (α : Type) [Finite α] :
    ∃ x : α → K, UnitCode v x := by
  let := Fintype.ofFinite α
  have go (s : Finset α) : ∃ x : α → K, (∀ i ∈ s, v (x i) ≤ 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | insert i s hi ih =>
      obtain ⟨x,h,g⟩ := ih
      obtain ⟨y,hy,u⟩ := freshUnit hv s x h
      have ne {j} (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
      refine ⟨Function.update x i y, ?_⟩
      simp only [Finset.forall_mem_insert,Function.update_self]
      refine ⟨⟨hy,fun _ hj => by simpa [ne hj] using h _ hj⟩,
        ⟨by simp, fun _ hj _ => by simpa [ne hj] using u _ hj⟩,
        fun j hj => ?_⟩

      rw [Function.update_of_ne (ne hj)]
      refine ⟨fun _ => ?_, fun k hk => by simpa [ne hk] using g j hj k hk⟩
      rw [← v.map_neg, neg_sub]
      exact u _ hj
  obtain ⟨x,h,g⟩ := go Finset.univ
  exact ⟨x,fun _ => h _ (Finset.mem_univ _),fun {_ _} => g _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
