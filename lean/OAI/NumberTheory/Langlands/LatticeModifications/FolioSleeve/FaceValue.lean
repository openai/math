module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Counting from breadth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

open Finset Vacuum

variable {d : Draft} {X : Badges} {c : Col}

lemma breadth_eq (d X c) : breadth d X c = scale d * width X c := rfl

lemma breadth_sum (d X c) :
    breadth d X c = ∑ x ∈ X, if x.col = c then scale d * x.q else 0 := by
  rw [breadth,Badges.width,Rat.cast_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x.col = c <;> simp [Badge.width,e]

lemma breadth_erase (k : breadth d X c = 0) (x) (m : x ∈ X) : x.col ≠ c := by
  intro e
  rw [breadth_sum] at k
  refine (sum_pos' ?_ ⟨x,m,?_⟩).ne' k
  · exact fun y _ => ite_nonneg (mul_pos (scale_pos _) (Rat.cast_pos.mpr y.pos)).le le_rfl
  · rw [ite_eq_left e]
    exact mul_pos (scale_pos _) (Rat.cast_pos.mpr x.pos)

lemma breadth_count {q : ℝ} {n : ℕ}
    (h : breadth d X c = n * q) (p : 0 < q)
    (a : ∀ x ∈ X, scale d * x.q = q) :
    (X.filter (fun x => x.col = c)).card = n := by
  rw [breadth_sum,← sum_filter,
    sum_congr rfl (fun x k => a x (mem_filter.mp k).1),sum_const,nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ p.ne' h

lemma size_of_ray {F : Face} {a : ℝ}
    (h : ∀ c, breadth d X c = if c ∈ F then a else 0) : size d X = F.card * a := by
  have s : (∑ c ∈ F, breadth d X c) = F.card * a := by simp [h]
  rw [← s]
  simp only [breadth_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x m => ?_
  have mem : x.col ∈ F := by
    by_contra n
    exact breadth_erase (by rw [h,ite_eq_right n]) x m rfl
  simp [mem]

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
