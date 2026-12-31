module

public import OAI.NumberTheory.Langlands.Recording.SP.Correction
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.Score.NormalizedBounds

/-!
# Deletion estimate
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Score Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] {C : Ac.{u}} [Abel C] [Measured C]
    [LengthComplete C] {X : S → C}


omit [Fintype I]

theorem budget [HasEase.{u}] {L : ℝ} (hl : 0 ≤ L) {F : Score (Sb (bipro X))}
    (hf : F.InRange (-1) 1) (p : S → Perm I) (A : Finset I) (l : List (I × I)) :
    L * ∑ i ∈ A, (sweep p L F A l).nd1 (sweep p L F (A.erase i) l) ≤ 1 := by
  let f l B := sweep p L F B l
  let D l i := (f l A).nd1 (f l (A.erase i))
  have H l B : (f l B).InRange (-1) 1 := range_sweep p hl hf _ _
  suffices L * ∑ i ∈ A, D l i + (f l A).npair (f l A) ≤ 1 from
    (le_add_of_nonneg_right (by rw [← nd2_zero_sq]; positivity)).trans this
  induction l with
  | nil =>
    simpa [D,f,sweep] using pow_le_pow_left₀ (nd2_nonneg ..) (hf.nd2_zero_le (by norm_num)) 2
  | cons a l ih =>
    rcases a with ⟨j,k⟩
    by_cases hj : j ∈ A
    · let l' := (j,k)::l
      let e := signFlip X (hit p j k)
      have row (B) (h : j ∈ B) : f l' B = ease e L (f l B) := by simp [l',f,sweep,h,e]
      have spec := HasEase.spec e rfl hl
      let fee := (f l A).nd1 (f l' A)
      have del (i) : D l' i ≤ (if j = i then fee else 0) + D l i := by
        unfold D
        split
        · rename_i h; subst i
          have erase : f l' (A.erase j) = f l (A.erase j) := by simp [l',f,sweep]
          unfold fee
          rw [erase,nd1_comm (f l A)]
          exact nd1_triangle (H _ _).l2.l1 (H _ _).l2.l1 (H _ _).l2.l1
        · rename_i h
          rw [zero_add,row _ hj,row _ (mem_erase.mpr ⟨h,hj⟩)]
          exact spec.nd1 (H _ _).l2 (H _ _).l2
      have dels := sum_le_sum (s:=A) (fun i _ => del i)
      rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => fee) hj] at dels
      have decay : L * fee + (f l' A).npair (f l' A) ≤ (f l A).npair (f l A) := by
        unfold fee; rw [row _ hj]
        exact spec.decay (H _ _).l2
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left dels hl) _)
      rw [mul_add, add_comm (L*fee),add_assoc]
      exact (add_le_add_right decay _).trans ih
    · simpa [D,f,sweep,hj] using ih

end OAI.NumberTheory.Langlands.Recording.SP
