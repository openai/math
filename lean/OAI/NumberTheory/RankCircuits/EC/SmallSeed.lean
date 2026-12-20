module
public import OAI.NumberTheory.RankCircuits.EC.Height

/-!
# A small seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base)

lemma small_seed : ∃ P ∈ E.seed, 0 < E.height P ∧ E.height P ≤ (3*(E.C:ℝ))^2 := by
  have c : 0 < (E.C:ℝ) := by exact_mod_cast E.C_pos
  let v : EuclideanSpace ℝ (Fin E.r) := EuclideanSpace.single ⟨0,E.r_pos⟩ (2*E.C)
  have nv : ‖v‖ = 2*E.C := by simp [v]
  obtain ⟨P,hp,h⟩ := E.dense v
  rw [dist_eq_norm] at h
  have d := abs_le.mp ((abs_norm_sub_norm_le (E.vec P) v).trans h)
  exact ⟨P,hp,pow_pos (by linarith) _,sq_le_sq' (by linarith) (by linarith)⟩

lemma zsmul_ne_of_height {P} (hp : 0 < E.height P) {n : ℤ} (hn : n ≠ 0) : n • P ≠ 0 := by
  intro e
  have h : 0 < E.height (n • P) := by rw [height_zsmul]; positivity
  simp [e] at h

lemma infinite_of_seeds : Set.Infinite (E.seed : Set Pt) := by
  obtain ⟨P,p,h,-⟩ := E.small_seed
  refine (Set.infinite_range_of_injective (f := fun n : ℤ => n • P) ?_).mono ?_
  · intro m n eq
    by_contra ne
    exact E.zsmul_ne_of_height h (sub_ne_zero.mpr ne) (by rwa [sub_smul,sub_eq_zero])
  · rintro _ ⟨n,rfl⟩
    exact E.seed.zsmul_mem p _

end OAI.NumberTheory.RankCircuits.EC.Base
