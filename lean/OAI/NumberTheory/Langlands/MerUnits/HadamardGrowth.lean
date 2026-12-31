module

public import OAI.NumberTheory.Langlands.MerUnits.Order
import OAI.NumberTheory.Langlands.MerUnits.Blaschke
import OAI.Analysis.Langlands.Disk.Borel
import OAI.Analysis.Langlands.Summable

/-!
# Counting and growth consequences of order at most one
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

open Analysis.Langlands

open Metric Filter

variable {f : MerUnits}

/-- Growth bound on shifted disks, with an optional constant to be absorbed. -/
theorem EntireOrderOne.disk_bound (hf : f.EntireOrderOne) (w : ℂ) (D : ℝ)
    {a : ℝ} (ha : 1 < a) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R → D ≤ C * R ^ a ∧
      ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖(f.translate w) z‖ ≤ Real.exp (C * R ^ a) := by
  obtain ⟨B, hB, hu⟩ := hf.growth a ha
  refine ⟨B * (3 + ‖w‖)^a + |D|, by positivity, fun R hR ↦ ?_⟩
  have hR' : 1 ≤ R ^ a := Real.one_le_rpow hR (by linarith)
  rw [add_mul, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  refine ⟨(le_abs_self D).trans ((le_mul_of_one_le_right (abs_nonneg D) hR').trans
    (le_add_of_nonneg_left (by positivity))), fun z hz ↦ ?_⟩
  rw [translate_apply]
  refine (hu _).trans (Real.exp_le_exp.mpr (le_add_of_le_of_nonneg ?_ (by positivity)))
  have : 0 ≤ a := by linarith
  gcongr
  nlinarith [norm_add_le z w, norm_nonneg w]

private theorem exists_center (f : MerUnits) : ∃ w : ℂ, f w ≠ 0 ∧ ‖w‖ ≤ 1 := by
  exact ((f.eventually_ne_zero 0).and (mem_of_superset
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one))
    (fun _ hw ↦ (mem_ball_zero_iff.mp hw).le))).exists

theorem EntireOrderOne.sum_ord_le (hf : f.EntireOrderOne) {a : ℝ} (ha : 1 < a) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℂ, (∀ z ∈ S, 1 + ‖z‖ ≤ R) →
      ∑ z ∈ S, (f.ord z : ℝ) ≤ C * R ^ a := by
  obtain ⟨w, h0, hw⟩ := exists_center f
  obtain ⟨B, hB, hu⟩ := hf.disk_bound w (-Real.log ‖f w‖) ha
  have hl2 := Real.log_pos one_lt_two
  refine ⟨2 * B / Real.log 2, by positivity, fun R hR S hS ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hu R hR
  let e : ℂ ↪ ℂ := ⟨fun z ↦ z - w, sub_left_injective⟩
  have hd : ∀ z ∈ S.map e, ‖z‖ ≤ R := by
    intro z hz
    obtain ⟨z, hz', rfl⟩ := Finset.mem_map.mp hz
    exact (norm_sub_le z w).trans (by linarith [hS z hz'])
  have h := two_pow_sum_ord_le (f := f.translate w)
    (fun z ↦ by rw [ord_translate]; exact hf.ord_nonneg _)
    (by simpa) (by positivity) hd (fun z hz ↦ hu z (mem_sphere_zero_iff_norm.mp hz).le)
  simp [e] at h
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_zpow,
    Int.cast_sum] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  linarith

theorem EntireOrderOne.goodCount (hf : f.EntireOrderOne) : GoodCount f.ord := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨C, hC, hu⟩ := hf.sum_ord_le hb
  have hw : ∀ z, (0 : ℝ) ≤ f.ord z := fun z ↦ by exact_mod_cast hf.ord_nonneg z
  simpa [abs_of_nonneg, hw] using summable_rpow_of_count (h := fun z ↦ 1 + ‖z‖)
    hw (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) (by linarith) hba hC.le hu

theorem goodCount_of_quot (hf : f.QuotOrderOne) : GoodCount f.ord := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  intro a ha
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_)
    ((hg.goodCount a ha).add (hh.goodCount a ha))
  rw [ord_div, Int.cast_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)

private theorem quot_bound {g h : MerUnits} (hfg : f * h = g)
    (hf : ∀ z, 0 ≤ f.ord z) (hh : ∀ z, 0 ≤ h.ord z)
    {A B R : ℝ} (hR : 0 < R)
    (hg : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖g z‖ ≤ Real.exp A)
    (hB : 0 < B)
    (hu : ∀ z : ℂ, ‖z‖ ≤ 2*R → ‖h z‖ ≤ Real.exp B)
    (hl : Real.exp (-B) ≤ ‖h 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z‖ ≤ Real.exp (A + 5*B) := by
  subst g
  have h0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hl)
  obtain ⟨b, hob, hab, hn, hb0⟩ := exists_remover hh h0 (2*R)
  have ha : AnalyticOnNhd ℂ (h * b : MerUnits) (ball 0 (2*R)) := fun z hz ↦
    (ord_nonneg_iff _ _).mp (hab z (ball_subset_closedBall hz))
  have hnz : ∀ z ∈ ball 0 (2*R), (h * b) z ≠ 0 := fun z hz ↦
    (ord_eq_zero_iff _ _).mp (hob z hz)
  have hbl : Real.exp (-B) ≤ ‖(h * b) 0‖ := by
    rw [mul_apply_left h0, norm_mul]
    exact hl.trans (le_mul_of_one_le_right (norm_nonneg _) hb0)
  have hlow := (Disk.borel hR ha hnz hB
    (fun _ ↦ multiplier_bound b hab hn (fun z hz ↦ hu z (mem_sphere_zero_iff_norm.mp hz).le))
    hbl).1 z hz
  have hzm : z ∈ ball 0 (2*R) := mem_ball_zero_iff.mpr (by linarith)
  have hag : ∀ z ∈ closedBall 0 (2*R), 0 ≤ (f * h * b).ord z := by
    intro z hz
    rw [mul_assoc, ord_mul]
    exact add_nonneg (hf _) (hab z hz)
  have hup := multiplier_bound b hag hn (fun z hz ↦ hg z (mem_sphere_zero_iff_norm.mp hz).le) hzm
  rw [mul_assoc, mul_apply_right f (hnz z hzm), norm_mul] at hup
  rw [show A + 5*B = A - -5*B by ring, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)).trans hup

theorem entireOrderOne_of_quot (hf : f.QuotOrderOne) (hn : ∀ z, 0 ≤ f.ord z) :
    f.EntireOrderOne := by
  obtain ⟨g, h, hg, hh, he⟩ := hf
  refine ⟨hn, fun a ha ↦ ?_⟩
  obtain ⟨w, h0, hw⟩ := exists_center h
  obtain ⟨A, hA, hg'⟩ := hg.disk_bound w 0 ha
  obtain ⟨B, hB, hh'⟩ := hh.disk_bound w (-Real.log ‖h w‖) ha
  refine ⟨A + 5*B, by positivity, fun z ↦ ?_⟩
  let R := 1 + ‖z‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hz : ‖z - w‖ ≤ R := (norm_sub_le z w).trans (by dsimp [R]; linarith)
  have he' : f.translate w * h.translate w = g.translate w := by
    rw [he, map_div, div_mul_cancel]
  obtain ⟨hl, hu⟩ := hh' R hr
  have hl' : Real.exp (-(B * R ^ a)) ≤ ‖(h.translate w) 0‖ := by
    rw [translate_apply, zero_add, ← Real.le_log_iff_exp_le (by positivity)]
    linarith
  have := quot_bound he' (fun z ↦ by rw [ord_translate]; exact hn _)
    (fun z ↦ by rw [ord_translate]; exact hh.ord_nonneg _) (by positivity)
    (hg' R hr).2 (by positivity) hu hl' hz
  rw [translate_apply, sub_add_cancel] at this
  rwa [add_mul, mul_assoc]

end OAI.NumberTheory.Langlands.MerUnits
