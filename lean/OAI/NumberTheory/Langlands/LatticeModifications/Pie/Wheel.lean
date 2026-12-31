module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Tariff
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gear for a meter tape

Temperature gap template. Each slot reads with its whole gap; equivalently,
prefix sums read with the differences of consecutive gaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pie

open MeterTree

structure Lever where
  rise : ℕ → ℝ
  one (n) : 1 ≤ rise n
  anti : Antitone rise

def Lever.power (r : Lever) (q : ℝ) (n : ℕ) := q⁻¹ ^ n * r.rise n

structure Gear (b : ℕ) where
  weight : Tape b ℝ
  one (w j) : 1 ≤ weight w j
  two (w j) : weight w j ≤ 2

namespace Gear

variable {b : ℕ} (g : Gear b) (r : Lever) (q : ℝ)

def pitch : Tape b ℝ := fun w j => ∑ k ∈ Finset.Ici j, g.weight w k

def trial (x : Tape b ℕ) (n : ℕ) : ℝ :=
  ∑ w : List.Vector (Option (Fin (2*b))) n, ∑ j, g.pitch w.1 j * x w.1 j

def score (x : Tape b ℕ) : ℝ := ∑' n, r.power q n * g.trial x n

def partialScore (x : Tape b ℕ) (N : ℕ) : ℝ :=
  ∑ n : Fin N, r.power q n * g.trial x n

lemma one_pitch (w j) : 1 ≤ g.pitch w j :=
  (g.one w j).trans (Finset.single_le_sum (f := g.weight w)
    (fun k _ ↦ zero_le_one.trans (g.one w k)) (Finset.mem_Ici.mpr le_rfl))

lemma pitch_lt (w) {j j'} (h : j < j') : 1 + g.pitch w j' ≤ g.pitch w j := by
  refine le_trans (add_le_add (g.one w j) (le_refl _)) ?_
  unfold pitch
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Ici.mpr le_rfl : j ∈ Finset.Ici j)]
  gcongr
  · intro k _ _
    exact zero_le_one.trans (g.one w k)
  intro k hk
  have := h.trans_le (Finset.mem_Ici.mp hk)
  exact Finset.mem_erase.mpr ⟨this.ne', Finset.mem_Ici.mpr this.le⟩

lemma pitch_bound (w j) : g.pitch w j ≤ 2 * (2*b : ℝ) := by
  calc
    _ ≤ ∑ k : Fin (2*b), g.weight w k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun k _ _ ↦ zero_le_one.trans (g.one w k))
    _ ≤ ∑ _k : Fin (2*b), (2:ℝ) := Finset.sum_le_sum fun _ _ ↦ g.two ..
    _ = _ := by simp [mul_comm]


variable {x : Tape b ℕ} {M : ℝ}

lemma trial_nonneg (x : Tape b ℕ) (n) : 0 ≤ g.trial x n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zero_le_one.trans (g.one_pitch ..)) (Nat.cast_nonneg _)

lemma trial_le (hx : ∀ w j, (x w j : ℝ) ≤ M) (n) :
    g.trial x n ≤ (2*b+1)^n * (2*(2*b)^2*M) := by
  unfold trial
  refine le_trans (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    mul_le_mul (g.pitch_bound ..) (hx ..) (Nat.cast_nonneg _) (by positivity)) ?_
  simp
  apply le_of_eq; ring

variable {q}

private lemma term (hq : 2*(2*b+1) ≤ q) (hM : 0 ≤ M)
    (hx : ∀ w j, (x w j : ℝ) ≤ M) (n : ℕ) :
    ‖r.power q n * g.trial x n‖ ≤ (2*(2*b)^2*M*r.rise 0) * (1/2)^n := by
  rw [mul_comm _ ((1/2:ℝ)^n)]
  have : 0 < q := lt_of_lt_of_le (by positivity) hq
  have : 0 ≤ r.rise n := zero_le_one.trans (r.one _)
  have : 0 ≤ r.rise 0 := zero_le_one.trans (r.one _)
  have := g.trial_nonneg x n
  rw [Lever.power, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ q⁻¹^n * r.rise 0 * ((2*b+1)^n * (2*(2*b)^2*M)) := by
      gcongr; exact r.anti n.zero_le; exact g.trial_le hx n
    _ = ((2*b+1)/q)^n * (2*(2*b)^2*M*r.rise 0) := by rw [div_pow]; ring
    _ ≤ _ := by gcongr 2; rw [div_le_iff₀ (by positivity)]; linarith


variable (hq : 2*(2*b+1) ≤ q) (hM : 0 ≤ M)
    (hx : ∀ w j, (x w j : ℝ) ≤ M)
include hq hM hx

lemma hasSum : HasSum (fun n ↦ r.power q n * g.trial x n) (g.score r q x) :=
  ((summable_geometric_two.mul_left _).of_norm_bounded (g.term r hq hM hx)).hasSum

lemma abs_sub_le (N) :
    |g.partialScore r q x N - g.score r q x| ≤
      (1/2)^N * (4*(2*b)^2*M*r.rise 0) := by
  have := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num)
    (g.term r hq hM hx) (g.hasSum r hq hM hx) N
  rw [Real.norm_eq_abs, ← Fin.sum_univ_eq_sum_range] at this
  exact this.trans_eq (by ring)

lemma abs_score_le :
    |g.score r q x| ≤ 4*(2*b)^2*M*r.rise 0 := by
  simpa [partialScore] using g.abs_sub_le r hq hM hx 0

end Gear
end OAI.NumberTheory.Langlands.LatticeModifications.Pie
