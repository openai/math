module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# RMS bounds
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

variable {I J E : Type*} [Fintype I] [Fintype J] [SeminormedAddCommGroup E]

/-- An RMS bound. -/
structure RMS (x : I → E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : ∑ i, ‖x i‖ ^ 2 ≤ (Fintype.card I : ℝ) * r ^ 2

namespace RMS

open WithLp Real

variable {x y : I → E} {r s : ℝ}

lemma mono (h : RMS x r) (hrs : r ≤ s) : RMS x s :=
  ⟨h.nonneg.trans hrs, h.bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.nonneg hrs _) (by positivity))⟩

lemma of_forall (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : RMS x r :=
  ⟨hr, (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans
    (by simp)⟩

lemma iff_norm (hr : 0 ≤ r) :
    RMS x r ↔ ‖toLp 2 x‖ ≤ √(Fintype.card I) * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact ⟨fun h ↦ h.bound, fun h ↦ ⟨hr, h⟩⟩

lemma pointwise (h : RMS x r) (i) : ‖x i‖ ≤ √(Fintype.card I) * r :=
  (PiLp.norm_apply_le (toLp 2 x) i).trans ((iff_norm h.nonneg).mp h)

lemma add (hx : RMS x r) (hy : RMS y s) : RMS (fun i ↦ x i + y i) (r+s) := by
  change RMS (x+y) _
  rw [iff_norm (add_nonneg hx.nonneg hy.nonneg), toLp_add, mul_add]
  exact (norm_add_le ..).trans (add_le_add ((iff_norm hx.nonneg).mp hx) ((iff_norm hy.nonneg).mp hy))

lemma neg (h : RMS x r) : RMS (fun i ↦ -x i) r :=
  ⟨h.nonneg, by simpa using h.bound⟩

lemma of_sub (hx : RMS x r) (hy : RMS (fun i ↦ y i - x i) s) :
    RMS y (r+s) := by simpa using hx.add hy

lemma close (hx : RMS x r) (hs : 0 ≤ s) (hy : ∀ i, ‖y i - x i‖ ≤ s) : RMS y (r+s) :=
  hx.of_sub (of_forall hs hy)

lemma equiv (h : RMS x r) (e : J ≃ I) : RMS (fun j ↦ x (e j)) r :=
  ⟨h.nonneg, by rw [Fintype.card_congr e, e.sum_comp (fun i ↦ ‖x i‖^2)]; exact h.bound⟩

lemma of_le_mul {F : Type*} [SeminormedAddCommGroup F] {z : I → F}
    (hx : RMS x r) (hs : 0 ≤ s) (h : ∀ i, ‖z i‖ ≤ s * ‖x i‖) : RMS z (s*r) := by
  refine ⟨mul_nonneg hs hx.nonneg,
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_left hx.bound (sq_nonneg _)

lemma prod {z : I × J → E} (hr : 0 ≤ r) (h : ∀ i, RMS (fun j ↦ z (i, j)) r) : RMS z r := by
  refine ⟨hr, ?_⟩
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun i _ ↦ (h i).bound).trans (by simp [mul_assoc])

end RMS

end OAI.NumberTheory.RankCircuits
