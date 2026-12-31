module

public import OAI.NumberTheory.Langlands.Ramp.Ramp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Uncrossing ramps

A relation stable under shifted sorting admits pairs converging pointwise
to the diagonal at the midpoint. We repeatedly uncross at a small fixed step
size, so the argument also works for unbounded ramps.
-/

@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Ramp

private theorem step_real {a b t : ℝ} (hab : b ≤ a) (ht : 0 ≤ t) :
    min a (b + t) + max b (a + -t) = a + b ∧
    |min a (b + t) - max b (a + -t)| ≤ max t (a - b - t) := by
  rcases le_total a (b + t) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    exact ⟨rfl, le_trans (by linarith : a - b ≤ t) (le_max_left ..)⟩
  · rw [min_eq_right h, max_eq_right (by linarith)]
    have h₁ := le_max_left t (a - b - t)
    have h₂ := le_max_right t (a - b - t)
    rw [_root_.abs_le]
    constructor
    · ring
    constructor <;> linarith

variable (P : Ramp → Ramp → Prop)
    (hstep : ∀ f g, P f g → ∀ t : ℝ, 0 ≤ t → P (f ⊓ g.add t) (g ⊔ f.add (-t)))
    (hsymm : ∀ f g, P f g → P g f)
    {f g : Ramp}

include hstep hsymm

private theorem approx_pair (h : P f g) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∃ a b : Ramp, P a b ∧ ∀ x, a x + b x = f x + g x ∧
      |a x - b x| ≤ max t (|f x - g x| - n * t) := by
  induction n with
  | zero =>
    exact ⟨f, g, h, fun _ => ⟨rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨a, b, hp, he⟩ := ih
    have hp' : P (a ⊔ b) (a ⊓ b) := by
      simpa [sup_comm] using hsymm _ _ (hstep a b hp 0 le_rfl)
    refine ⟨_, _, hstep _ _ hp' t ht, fun x => ?_⟩
    have hs := step_real (min_le_left (a x) (b x) |>.trans (le_max_left _ (b x))) ht
    simp only [inf_apply, sup_apply, add_apply, Nat.cast_succ]
    refine ⟨hs.1.trans ((max_add_min ..).trans (he x).1), ?_⟩
    refine hs.2.trans (max_le (le_max_left ..) ?_)
    rw [max_sub_min_eq_abs, abs_sub_comm (b x)]
    rcases le_max_iff.mp (he x).2 with h' | h'
    · exact (le_trans (by linarith : |a x - b x| - t ≤ t) (le_max_left ..))
    · exact le_trans (by linarith) (le_max_right ..)

theorem tendsto_midpoint_of_uncross (h : P f g) :
    ∃ a b : ℕ → Ramp, (∀ n, P (a n) (b n)) ∧
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f.mix g (1 / 2) x))) ∧
      (∀ x, Tendsto (fun n => b n x) atTop (𝓝 (f.mix g (1 / 2) x))) := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have big (n : ℕ) : ∃ k : ℕ, (n : ℝ) < k * t n := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / t n)
    exact ⟨k, (div_lt_iff₀ (ht n)).mp hk⟩
  choose k hk using big
  choose a b hp he using fun n => approx_pair P hstep hsymm h (ht n).le (k n)
  have hnear (x) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, dist (a n x) (f.mix g (1 / 2) x) < ε ∧
        dist (b n x) (f.mix g (1 / 2) x) < ε := by
    have htend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [htend.eventually (gt_mem_nhds hε),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x - g x|)]
      with n hn hn'
    have hs := (he n x).1
    have hd : |a n x - b n x| < ε :=
      (he n x).2.trans_lt (max_lt hn (by linarith [hk n]))
    rw [Real.dist_eq, Real.dist_eq, mix_apply _ _ (by norm_num) (by norm_num)]
    rw [abs_lt] at hd
    rw [abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  exact ⟨a, b, hp,
    fun x => Metric.tendsto_nhds.mpr fun ε hε => (hnear x ε hε).mono (fun _ => And.left),
    fun x => Metric.tendsto_nhds.mpr fun ε hε => (hnear x ε hε).mono (fun _ => And.right)⟩

theorem midpoint_of_uncross
    (hlim : ∀ (a b : ℕ → Ramp) (c : Ramp), (∀ n, P (a n) (b n)) →
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (c x))) →
      (∀ x, Tendsto (fun n => b n x) atTop (𝓝 (c x))) →
      P c c)
    (h : P f g) : P (f.mix g (1 / 2)) (f.mix g (1 / 2)) := by
  obtain ⟨a, b, hp, ha, hb⟩ := tendsto_midpoint_of_uncross P hstep hsymm h
  exact hlim a b _ hp ha hb

end OAI.NumberTheory.Langlands.Ramp
