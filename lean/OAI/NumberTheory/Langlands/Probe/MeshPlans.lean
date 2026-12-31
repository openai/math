module

public import OAI.NumberTheory.Langlands.Probe.Meshes
public import OAI.NumberTheory.Langlands.Probe.Zoom
public import OAI.NumberTheory.Langlands.Probe.Gauge
import OAI.NumberTheory.Langlands.Probe.Angles

/-!
# Choice of test boxes and budgets for fine meshes

Rational boxes near specified widths and a conversion of accuracy tables
to funding gauges.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open Topology

variable {ι : Type} [Fintype ι]

lemma box_finite (d : ι → ℕ) (x) : (box d x).Finite := by
  classical
  refine (Set.Finite.pi (fun i => Set.finite_Icc (x i) (x i + (d i : ℤ)))).subset ?_
  exact fun _ h i _ => h i

namespace Zoom

variable (u : Zoom ι) (d : ι → ℕ) (z : ι → ℂ)

omit [Fintype ι] in
lemma realInt_zero : realInt (0 : ι → ℤ) = real 0 := by ext; simp [realInt, real]

lemma param_right_zero :
    right d (u.param z) (realInt 0) = right d z (real u.origin) := by
  rw [realInt_zero, param_right, level_zero]

lemma param_left_zero :
    left d (u.param z) (realInt 0) = left d z (real u.origin) := by
  rw [realInt_zero, param_left, level_zero]

/-- Bounded evaluation range factor. -/
def radius (H R : ℝ) : ℝ := (|R| + 1) * (2 * H)

variable {z} (hz : z ∈ upper)
include hz

omit [Fintype ι] in
lemma exists_at (x : ι → ℚ) {H : ℝ} (hH : 0 < H) :
    ∃ u : Zoom ι, u.origin = x ∧ (∀ i, H ≤ (u.param z i).im) ∧
      ∀ R : ℝ, (∀ i, |(z i).re + x i| ≤ R * (z i).im) →
        Near (u.param z) 0 (radius H R) := by
  have two : 0 < 2 * H := by positivity
  choose s lo hi using fun i =>
    exists_rat_btwn (div_lt_div_of_pos_left (hz i) hH (show H < 2 * H by linarith))
  let u : Zoom ι := ⟨s,x,fun i => by exact_mod_cast (div_pos (hz i) two).trans (lo i)⟩
  refine ⟨u,rfl,fun i => ?_,fun R b i => ?_⟩
  · rw [u.param_im, le_div_iff₀ (u.step_pos i), mul_comm]
    exact ((lt_div_iff₀ hH).mp (hi i)).le
  · simp only [u.param_re, u.param_im, Pi.zero_apply, Int.cast_zero, add_zero, abs_div,
      abs_of_pos (u.step_pos i)]
    have l : (z i).im / u.step i ≤ 2 * H := by
      rw [div_le_iff₀ (u.step_pos i), mul_comm]
      exact ((div_lt_iff₀ two).mp (lo i)).le
    have one : 1 ≤ |R| + 1 := le_add_of_nonneg_left (abs_nonneg _)
    refine ⟨?_, l.trans (le_mul_of_one_le_left two.le one)⟩
    apply (div_le_div_of_nonneg_right (b i) (u.step_pos i).le).trans
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith [le_abs_self R]) l (div_pos (hz i) (u.step_pos i)).le
      (by positivity)

omit [Fintype ι] in
lemma exists_small (x : ι → ℚ) {H r : ℝ} (hH : 0 < H) (hr : 0 < r) :
    ∃ u : Zoom ι, u.origin = x ∧ (∀ i, H ≤ (u.param z i).im) ∧
      ∀ j ∈ box d 0, ∀ i, |(u.index j i : ℝ) - x i| < r := by
  choose s pos hi using fun i =>
    exists_rat_btwn (lt_min (div_pos (hz i) hH) (show 0 < r / (d i + 1 : ℝ) by positivity))
  let u : Zoom ι := ⟨s,x,fun i => by exact_mod_cast pos i⟩
  refine ⟨u,rfl,fun i => ?_, fun j hj i => ?_⟩
  · rw [u.param_im, le_div_iff₀ (u.step_pos i), mul_comm]
    exact ((lt_div_iff₀ hH).mp ((lt_min_iff.mp (hi i)).1)).le
  · obtain ⟨l,h⟩ := hj i
    simp only [Pi.zero_apply, zero_add] at l h
    rw [u.index_apply, show u.origin = x from rfl]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (mul_nonneg (u.step_pos i).le (by exact_mod_cast l))]
    have l' : (j i : ℝ) ≤ d i := by exact_mod_cast h
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (show (j i : ℝ) ≤ d i + 1 by linarith) (u.step_pos i).le)
    exact (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp (hi i)).2

end Zoom

namespace MeshTable

structure Request (ι : Type) where
  u : Zoom ι
  ε : ℝ
  pos : 0 < ε
  le : ε ≤ 1/4
  R : ℝ

variable (B : MeshTable) (d : ι → ℕ) (z : ι → ℂ) (x : ι → ℝ) (r δ : ℝ)

structure Good (p : Request ι) : Prop where
  height : ∀ i, B.height p.ε ≤ (p.u.param z i).im
  near : Near (p.u.param z) 0 p.R
  in_box : ∀ j ∈ box d 0, ∀ i, |(p.u.index j i : ℝ) - x i| < r
  right' : right d (p.u.param z) (realInt 0) + 3 * p.ε ≤ right d z x + δ
  left' : left d (p.u.param z) (realInt 0) + 3 * p.ε ≤ left d z x + δ

lemma exists_plan :
    ∃ p : Request ι, z ∈ upper → 0 < r → 0 < δ → B.Good d z x r δ p := by
  by_cases h : z ∈ upper ∧ 0 < r ∧ 0 < δ
  swap
  · exact ⟨⟨.refl _,_,by norm_num,le_refl (1/4),0⟩,
      fun hz hr hδ => (h ⟨hz,hr,hδ⟩).elim⟩
  obtain ⟨hz,hr,hδ⟩ := h
  let ε := min (δ / 4) (1 / 4)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have es : ε ≤ δ / 4 := min_le_left ..
  have eventually : ∀ᶠ y in 𝓝 x,
      right d z y < right d z x + ε ∧ left d z y < left d z x + ε :=
    ((continuous_right d hz).continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).and
      ((continuous_left d hz).continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))
  obtain ⟨a,ha,hangle⟩ := Metric.eventually_nhds_iff.mp eventually
  choose y l h using fun i => exists_rat_btwn
    (lt_add_of_pos_right (x i) (lt_min ha (half_pos hr)))
  have dist : dist (real y) x < min a (r/2) := by
    refine (dist_pi_lt_iff (lt_min ha (half_pos hr))).2 ?_
    intro i
    rw [Real.dist_eq, real, abs_of_pos (sub_pos.mpr (l i))]
    exact sub_lt_iff_lt_add'.mpr (h i)
  obtain ⟨angr,angl⟩ := hangle (lt_min_iff.mp dist).1
  obtain ⟨u,ho,hh,hbox⟩ := Zoom.exists_small d hz y (B.height_pos ε) (half_pos hr)
  obtain ⟨R,bd⟩ := (Set.finite_range
    (fun i => max |(u.param z i).re| (u.param z i).im)).bddAbove
  refine ⟨⟨u,ε,he,min_le_right ..,R⟩, fun _ _ _ => ⟨hh,?_,?_,?_,?_⟩⟩ <;> dsimp
  · intro i
    simpa using (max_le_iff.mp (bd (Set.mem_range_self i)))
  · intro j hj i
    have w := (dist_pi_lt_iff (half_pos hr)).mp (lt_min_iff.mp dist).2 i
    rw [Real.dist_eq, real] at w
    rw [← sub_add_sub_cancel _ (y i : ℝ)]
    exact (abs_add_le _ _).trans_lt (by linarith [hbox j hj i])
  · rw [Zoom.param_right_zero, ho]
    linarith
  · rw [Zoom.param_left_zero, ho]
    linarith

def plan : Request ι := (exists_plan B d z x r δ).choose

lemma plan_good (hz : z ∈ upper) (hr : 0 < r) (hδ : 0 < δ) :
    B.Good d z x r δ (B.plan d z x r δ) := (exists_plan ..).choose_spec hz hr hδ

/-- Funding gauge for a given mesh table. -/
def gauge : Gauge ι where
  eval R := B.cost 1 (Zoom.radius (B.height 1) R) * 2
  eval_pos _ := mul_pos (B.cost_pos ..) (by norm_num)
  tests z x r δ :=
    ((box_finite d 0).image (B.plan d z x r δ).u.index).toFinset
  recover z x r δ :=
    let p := B.plan d z x r δ
    2 * p.ε⁻¹ * B.cost p.ε p.R
  recover_pos z x r δ :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (B.plan d z x r δ).pos)) (B.cost_pos ..)

lemma mem_tests (t) :
    t ∈ (B.gauge d).tests z x r δ ↔
      ∃ j ∈ box d 0, (B.plan d z x r δ).u.index j = t := by
  simp [gauge]

end MeshTable
end OAI.NumberTheory.Langlands.Probe
