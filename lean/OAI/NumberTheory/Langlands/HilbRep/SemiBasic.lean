module

public import OAI.NumberTheory.Langlands.HilbRep.Semi
public import OAI.NumberTheory.Langlands.HilbRep.SmoothAction

/-!
# Seminorms of smooth vectors: estimates

We show the seminorms are continuous and characterize them as the maximum Hilbert
norm of derived action by lists. In particular this gives a bound on `sρ` in terms
of the adjoint action with no loss of derivatives.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieAlg Metric

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

@[simp]
lemma semi_zero_apply (v : π.Smooth) : π.semi 0 v = ‖(v : π)‖ := rfl

lemma semi_mono : Monotone π.semi := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [semi]
  exact le_sup_left

lemma norm_le_semi (n : ℕ) (v : π.Smooth) : ‖(v : π)‖ ≤ π.semi n v :=
  π.semi_mono (Nat.zero_le n) v

private lemma semi_succ_aux (n : ℕ) (h : Continuous (π.semi n)) (v : π.Smooth) :
    π.semi (n+1) v = max (π.semi n v)
      (sSup ((fun X => π.semi n (π.dρ X v)) '' closedBall 0 1)) := by
  rw [semi, Seminorm.sup_apply, Seminorm.iSup_apply]
  · rw [Set.image_eq_range]
    rfl
  · refine Seminorm.bddAbove_range_iff.mpr fun w =>
      (isCompact_range ((h.comp (π.continuous_dρ w)).comp continuous_subtype_val)).bddAbove

lemma continuous_semi (n : ℕ) : Continuous (π.semi n) := by
  induction n with
  | zero => exact π.sVal.continuous.norm
  | succ n ih =>
    change Continuous (fun v => π.semi (n+1) v)
    simp_rw [π.semi_succ_aux n ih]
    exact ih.max ((isCompact_closedBall 0 1).continuous_sSup
      (ih.comp (π.continuous_dρ_apply continuous_snd continuous_fst)))

lemma semi_succ_le_iff (n : ℕ) (v : π.Smooth) (c : ℝ) :
    π.semi (n+1) v ≤ c ↔
      π.semi n v ≤ c ∧ ∀ X, ‖X‖ ≤ 1 → π.semi n (π.dρ X v) ≤ c := by
  rw [π.semi_succ_aux n (π.continuous_semi n), max_le_iff, csSup_le_iff]
  · simp only [Set.forall_mem_image, mem_closedBall, dist_zero_right]
  · exact ((isCompact_closedBall 0 1).image
      ((π.continuous_semi n).comp (π.continuous_dρ v))).bddAbove
  · exact Set.Nonempty.image _ ⟨0, by simp⟩

lemma semi_smul_real (n : ℕ) (r : ℝ) (v : π.Smooth) :
    π.semi n (r • v) = ‖r‖ * π.semi n v :=
  map_smul_eq_mul ((π.semi n).restrictScalars ℝ) _ _

lemma semi_dρ_le (n : ℕ) (X : LieAlg G) (v : π.Smooth) :
    π.semi n (π.dρ X v) ≤ ‖X‖ * π.semi (n+1) v := by
  by_cases hX : X = 0
  · simp [hX]
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have h := ((π.semi_succ_le_iff n v _).mp le_rfl).2 (‖X‖⁻¹ • X)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
  rwa [dρ_smul, smul_apply, semi_smul_real, norm_inv, norm_norm, inv_mul_le_iff₀ hpos] at h

lemma semi_dρs_le (n : ℕ) (xs : List (LieAlg G)) (v : π.Smooth) :
    π.semi n (π.dρs xs v) ≤ (xs.map norm).prod * π.semi (n + xs.length) v := by
  induction xs generalizing n with
  | nil => simp
  | cons X xs ih =>
    rw [dρs_cons, List.map_cons, List.prod_cons, List.length_cons,
      ← Nat.add_assoc, Nat.add_right_comm, mul_assoc]
    exact (π.semi_dρ_le _ _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg X))

lemma norm_dρs_le (xs : List (LieAlg G)) (v : π.Smooth) :
    ‖(π.dρs xs v : π)‖ ≤ (xs.map norm).prod * π.semi xs.length v := by
  simpa only [Nat.zero_add, semi_zero_apply] using π.semi_dρs_le 0 xs v

lemma norm_dρs_le_of_forall_le {c : ℝ} (hc : 1 ≤ c) {xs : List (LieAlg G)} {n : ℕ}
    (hn : xs.length ≤ n) (hxs : ∀ X ∈ xs, ‖X‖ ≤ c) (v : π.Smooth) :
    ‖(π.dρs xs v : π)‖ ≤ c ^ n * π.semi n v := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine (π.norm_dρs_le xs v).trans
    (mul_le_mul ?_ (π.semi_mono hn v) (apply_nonneg _ _) (pow_nonneg hc0 n))
  refine le_trans ?_ (pow_le_pow_right₀ hc hn)
  clear hn
  induction xs with
  | nil => simp
  | cons X xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [List.forall_mem_cons] at hxs
    exact (mul_le_mul_of_nonneg_left (ih hxs.2) (norm_nonneg X)).trans
      (mul_le_mul_of_nonneg_right hxs.1 (pow_nonneg hc0 _))

lemma semi_le_iff (n : ℕ) (v : π.Smooth) (c : ℝ) :
    π.semi n v ≤ c ↔
    ∀ xs : List (LieAlg G), xs.length ≤ n → (∀ X ∈ xs, ‖X‖ ≤ 1) →
      ‖(π.dρs xs v : π)‖ ≤ c := by
  constructor
  · intro h xs hn hxs
    refine le_trans ?_ h
    simpa only [one_pow, one_mul] using π.norm_dρs_le_of_forall_le le_rfl hn hxs v
  · induction n generalizing v with
    | zero => exact fun h => h [] le_rfl (by simp)
    | succ n ih =>
      intro h
      refine (π.semi_succ_le_iff n v c).mpr ⟨ih v (fun xs hn => h xs (Nat.le_succ_of_le hn)), ?_⟩
      intro X hX
      refine ih _ (fun xs hn hxs => ?_)
      have := h (xs ++ [X]) (by simpa using hn)
        (by rw [List.forall_mem_append]; exact ⟨hxs, by simpa using hX⟩)
      rw [dρs_append] at this
      exact this

/-- Bound the action on smooth vectors in terms of the adjoint action. -/
lemma semi_sρ_le (n : ℕ) (g : G) (v : π.Smooth) {c : ℝ} (hc : 1 ≤ c)
    (had : ∀ X, ‖Ad g⁻¹ X‖ ≤ c * ‖X‖) :
    π.semi n (π.sρ g v) ≤ ‖π.ρ g‖ * c ^ n * π.semi n v := by
  rw [semi_le_iff, mul_assoc]
  intro xs hn hxs
  rw [dρs_sρ, val_sρ]
  refine ((π.ρ g).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine π.norm_dρs_le_of_forall_le hc (by rwa [List.length_map]) ?_ v
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
  exact (had X).trans (mul_le_of_le_one_right (zero_le_one.trans hc) (hxs X hX))

end OAI.NumberTheory.Langlands.HilbRep
