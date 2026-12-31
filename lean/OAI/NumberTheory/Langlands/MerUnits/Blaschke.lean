module

public import OAI.NumberTheory.Langlands.MerBasic
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax

/-!
# Blaschke products and Jensen estimate
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

open Metric Complex Filter Classical

variable {R : ℝ}

private def basicFactor {w : ℂ} (hw : w ∈ ball 0 R) : MerUnits :=
  ofMer ⟨canonicalFactor R w, fun _ ↦ meromorphicNFOn_canonicalFactor hw trivial⟩ (by
    intro h
    have h0 := congrArg (fun f : Mer => f (R : ℂ)) h
    have hR : (R : ℂ) ∈ sphere 0 R := by simp [abs_of_pos (pos_of_mem_ball hw)]
    exact one_ne_zero ((norm_canonicalFactor_eval_circle_eq_one hw hR).symm.trans
      (norm_eq_zero.mpr h0)))

private theorem ord_basicFactor {w z : ℂ} (hw : w ∈ ball 0 R) (hz : z ∈ closedBall 0 R) :
    (basicFactor hw).ord z = if z = w then -1 else 0 := by
  split
  · subst z
    rw [ord_eq_iff]
    change meromorphicOrderAt (canonicalFactor R w) w = _
    simp [meromorphicOrderAt_canonicalFactor hw]
  · exact (ord_eq_zero_iff _ _).mpr (canonicalFactor_ne_zero hw hz ‹_›)

private theorem norm_basicFactor_zero {w : ℂ} (hw : w ∈ ball 0 R) :
    ‖basicFactor hw 0‖ = R / ‖w‖ := by
  change ‖canonicalFactor R w 0‖ = _
  have hr := pos_of_mem_ball hw
  simp [canonicalFactor_apply, abs_of_pos hr, sq, mul_div_mul_left _ _ hr.ne']

/-- Reciprocal Blaschke product carrying the negative of a given divisor in the disk. -/
theorem exists_multiplier (d : ℂ → ℤ) (h0 : d 0 = 0) (S : Finset ℂ)
    (hS : ∀ w ∈ S, w ∈ ball 0 R) :
    ∃ b : MerUnits,
      (∀ z ∈ closedBall 0 R, b.ord z = if z ∈ S then -d z else 0) ∧
      (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧
      ‖b 0‖ = ∏ w ∈ S, (R / ‖w‖) ^ d w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert w S hw ih =>
    rw [Finset.forall_mem_insert] at hS
    obtain ⟨b, hb, hn, hz⟩ := ih hS.2
    refine ⟨(basicFactor hS.1) ^ d w * b, ?_, ?_, ?_⟩
    · intro z hz
      rw [ord_mul, hb z hz, ord_zpow, ord_basicFactor _ hz]
      by_cases h : z = w
      · subst z; simp [hw]
      · simp [h]
    · intro z hz
      have hnz : b z ≠ 0 := norm_ne_zero_iff.mp (by simp [hn z hz])
      have hbf : ‖basicFactor hS.1 z‖ = 1 := norm_canonicalFactor_eval_circle_eq_one hS.1 hz
      rw [mul_apply_right _ hnz, zpow_apply, norm_mul, norm_zpow, hbf, one_zpow, hn z hz,
        mul_one]
    · have hb0 : b 0 ≠ 0 := by
        rw [← ord_eq_zero_iff, hb _ (mem_closedBall_self (pos_of_mem_ball hS.1).le)]
        simp [h0]
      rw [Finset.prod_insert hw, mul_apply_right _ hb0, zpow_apply, norm_mul,
        norm_zpow, norm_basicFactor_zero, hz]

variable {f : MerUnits}

theorem multiplier_bound (b : MerUnits)
    (ha : ∀ z ∈ closedBall 0 R, 0 ≤ (f * b).ord z)
    (hn : ∀ z ∈ sphere 0 R, ‖b z‖ = 1)
    {C : ℝ} (hf : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ C)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖(f * b) z‖ ≤ C := by
  have hd : DifferentiableOn ℂ (f * b : MerUnits) (closure (ball 0 R)) := fun z hz ↦
    ((ord_nonneg_iff _ _).mp
      (ha z (closure_ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
    (fun w hw ↦ ?_) (subset_closure hz)
  rw [frontier_ball _ (pos_of_mem_ball hz).ne'] at hw
  have hnz : b w ≠ 0 := norm_ne_zero_iff.mp (by simp [hn w hw])
  rw [mul_apply_right _ hnz, norm_mul, hn w hw, mul_one]
  exact hf w hw

theorem finite_ord_ne_zero_compact (f : MerUnits) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | f.ord z ≠ 0}.Finite := by
  refine hK.finite_sdiff_of_mem_codiscreteWithin (s := {z | f.ord z = 0}) ?_
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  exact fun z _ ↦ mem_of_superset (f.eventually_ne_zero z)
    fun _ hw ↦ Or.inl ((ord_eq_zero_iff _ _).mpr hw)

/-- Blaschke multiplier removing selected zeros. -/
theorem exists_multiplier_ge (hf : ∀ z, 0 ≤ f.ord z) (h0 : f 0 ≠ 0)
    (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ ball 0 R)
    {q : ℝ} (hq : 0 < q) (hqS : ∀ w ∈ S, q * ‖w‖ ≤ R) :
    ∃ b : MerUnits,
      (∀ z ∈ closedBall 0 R, b.ord z = if z ∈ S then -f.ord z else 0) ∧
      (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧
      q ^ (∑ w ∈ S, f.ord w) ≤ ‖b 0‖ := by
  rw [← ord_eq_zero_iff] at h0
  obtain ⟨b, hb, hn, hz⟩ := exists_multiplier f.ord h0 S hS
  refine ⟨b, hb, hn, ?_⟩
  have eq (T : Finset ℂ) : q ^ (∑ w ∈ T, f.ord w) = ∏ w ∈ T, q ^ f.ord w := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq.ne', ih]
  rw [hz, eq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun w hw ↦ ?_)
  by_cases he : w = 0
  · simp [he, h0]
  exact zpow_le_zpow_left₀ (hf _) hq.le
    ((le_div_iff₀ (norm_pos_iff.mpr he)).mpr (hqS w hw))

/-- Jensen estimate with radii in ratio two. -/
theorem two_pow_sum_ord_le (hf : ∀ z, 0 ≤ f.ord z) (h0 : f 0 ≠ 0)
    (hR : 0 < R) {S : Finset ℂ} (hS : ∀ w ∈ S, ‖w‖ ≤ R)
    {C : ℝ} (hu : ∀ z ∈ sphere 0 (2*R), ‖f z‖ ≤ C) :
    ‖f 0‖ * (2 : ℝ) ^ (∑ w ∈ S, f.ord w) ≤ C := by
  obtain ⟨b, hb, hn, hz⟩ := exists_multiplier_ge (R := 2*R) hf h0 S
    (fun w hw ↦ mem_ball_zero_iff.mpr ((hS w hw).trans_lt (by linarith))) zero_lt_two
    (fun w hw ↦ by gcongr; exact hS w hw)
  refine le_trans ?_ (multiplier_bound b (fun z hw ↦ ?_) hn hu (mem_ball_self (by positivity)))
  · rw [mul_apply_left h0, norm_mul]; gcongr
  · rw [ord_mul, hb z hw]; split <;> simp [hf]

/-- Remove all zeros strictly inside the disk. -/
theorem exists_remover (hf : ∀ z, 0 ≤ f.ord z) (h0 : f 0 ≠ 0) (R : ℝ) :
    ∃ b : MerUnits, (∀ z ∈ ball 0 R, (f * b).ord z = 0) ∧
      (∀ z ∈ closedBall 0 R, 0 ≤ (f * b).ord z) ∧
      (∀ z ∈ sphere 0 R, ‖b z‖ = 1) ∧ 1 ≤ ‖b 0‖ := by
  have hfin : {z ∈ ball 0 R | f.ord z ≠ 0}.Finite :=
    (f.finite_ord_ne_zero_compact (isCompact_closedBall 0 R)).subset
      fun _ hz ↦ ⟨ball_subset_closedBall hz.1, hz.2⟩
  have hS : ∀ w ∈ hfin.toFinset, w ∈ ball 0 R :=
    fun _ hw ↦ (hfin.mem_toFinset.mp hw).1
  obtain ⟨b, hb, hn, hz⟩ := exists_multiplier_ge hf h0 _ hS zero_lt_one (fun w hw ↦ by
    rw [one_mul]; exact (mem_ball_zero_iff.mp (hS w hw)).le)
  refine ⟨b, fun z hw ↦ ?_, fun z hw ↦ ?_, hn, by simpa using hz⟩
  · rw [ord_mul, hb z (ball_subset_closedBall hw)]
    by_cases h : f.ord z = 0 <;> simp [mem_ball_zero_iff.mp hw, h]
  · rw [ord_mul, hb z hw]; split <;> simp [hf]

end OAI.NumberTheory.Langlands.MerUnits
