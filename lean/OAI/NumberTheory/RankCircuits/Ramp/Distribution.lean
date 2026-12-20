module
-- OAI.NumberTheory.EllipticRank: lazy smoothing schedule.

public import OAI.NumberTheory.RankCircuits.Ramp.Design

/-!
CDF estimates for the ramp averaging scheme.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open Leaf

namespace Design

theorem avg_add_const (t : Tree) (f : ℕ → ℝ) (c : ℝ) :
    t.avg (fun i => f i + c) = t.avg f + c := by
  induction t generalizing f with
  | nil => rfl
  | cons b t ih =>
    rw [Tree.avg_cons,Tree.avg_cons, ih (fun i => f (2*i)), ih (fun i => f (2*i+1))]
    ring

def count (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, if (i:ℝ) ≤ x then 1 else 0

theorem count_est (n : ℕ) (x : ℝ) :
    min (n:ℝ) (max x 0) ≤ count n x ∧ count n x ≤ min (n:ℝ) (max (x+1) 0) := by
  unfold count
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    constructor <;> cash
  | succ n ih =>
    rw [Finset.sum_range_succ]
    split <;> constructor <;> cash

theorem count_upper (n : ℕ) {x y : ℝ} (h : x ≤ y) :
    count n y ≤ count n x + (y-x+1) := by
  cash [count_est n x, count_est n y]

theorem count_lower (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ n) :
    count n x ≤ count n y + (x-y+1) := by
  cash [count_est n x, count_est n y]

variable (k : ℕ) (b : Schedule) (m : ℕ)

def cdf (x : ℝ) : ℝ :=
  (tree k b m).avg (fun i => if (stamp k b m i : ℝ) ≤ x then 1 else 0)

theorem cdf_eq (x : ℝ) :
    cdf k b m x = (Tree.uniform b.depth).avg
      (fun i => count (2^k) (x - delay b m i) / 2^k) := by
  rw [cdf, avg_stamp k b m (fun i => if (i:ℝ) ≤ x then 1 else 0)]
  apply Tree.avg_congr; intro i _
  rw [count,Tree.avg_uniform]
  simp only [Nat.cast_add, le_sub_iff_add_le']

theorem cdf_upper {x y : ℝ} (h : x ≤ y) :
    cdf k b m y ≤ cdf k b m x + (y-x+1)/2^k := by
  rw [cdf_eq,cdf_eq, ← avg_add_const]
  apply Tree.avg_mono; intro i _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  cash [count_upper (2^k) (sub_le_sub_right h (delay b m i))]

theorem cdf_lower {x y : ℝ} (hx : m ≤ x) (hy : y ≤ 2^k) :
    cdf k b m x ≤ cdf k b m y + (x-y+1)/2^k := by
  rw [cdf_eq,cdf_eq, ← avg_add_const]
  apply Tree.avg_mono; intro i _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  cash [count_lower (2^k) (x:=x-delay b m i) (y:=y-delay b m i)
    (by cash [delay_le b m i]) (by cash)]

theorem cdf_mono {x y : ℝ} (h : x ≤ y) :
    cdf k b m x ≤ cdf k b m y := by
  apply Tree.avg_mono; intro i _
  split <;> split <;> cash

theorem cdf_bounds (x : ℝ) : 0 ≤ cdf k b m x ∧ cdf k b m x ≤ 1 :=
  ⟨Tree.le_avg (by intros; split <;> cash), Tree.avg_le (by intros; split <;> cash)⟩

theorem cdf_zero {x : ℝ} (h : x < 0) : cdf k b m x = 0 := by
  apply le_antisymm _ (cdf_bounds ..).1
  apply Tree.avg_le; intro i _
  rw [ite_eq_right (by cash)]

theorem cdf_one {x : ℝ} (h : m + 2^k ≤ x) : cdf k b m x = 1 := by
  apply le_antisymm (cdf_bounds ..).2
  apply Tree.le_avg; intro i _
  rw [ite_eq_left (by cash [stamp_le k b m i])]

end Design

end OAI.NumberTheory.RankCircuits.Ramp
