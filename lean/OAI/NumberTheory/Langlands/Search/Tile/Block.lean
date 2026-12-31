module

public import OAI.NumberTheory.Langlands.Search.Tile.Price

/-!
# Block staffing

Quantitative zoom conditions ensuring repetition of each menu bid
occupies near its budgeted area.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n k : ℕ} {a : Ax g} {c : ℝ}

def reserve (k : ℕ) := (hi k - lo k) / 2

lemma reserve_pos (k : ℕ) : 0 < reserve k := half_pos (sub_pos.mpr (lo_lt k))

lemma reserve_le (k : ℕ) : reserve k ≤ hi k := by
  unfold reserve
  linarith [lo_pos k, hi_pos k]

lemma hi_le (k : ℕ) : hi k ≤ 1 :=
  div_le_self zero_le_one (by linarith [(show (0 : ℝ) ≤ k from Nat.cast_nonneg k)])

namespace Shape

/-- Repetitions in one block. -/
structure Staffed (r : Shape) (n k : ℕ) (a : Ax g) : Prop where
  seats : r.count n k a ≤ T g n
  charge : r.count n k a * r.charge n a ≤ hi k
  spend : strata n * (r.count n k a * r.area) ∈ Set.Icc (lo k) (hi k)

lemma staffed {r : Shape}
    (many : 1 ≤ T g n * r.charge n a)
    (small : r.charge n a ≤ reserve k)
    (le : strata n * r.area ≤ r.charge n a)
    (ge : r.charge n a - strata n * r.area ≤ reserve k * r.charge n a) :
    r.Staffed n k a := by
  have pos := pos_of_mul_pos_right (zero_lt_one.trans_le many) (T_pos' ..).le
  have up : r.count n k a * r.charge n a ≤ hi k :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (hi_pos k).le pos.le))
  have one := up.trans (hi_le k)
  refine ⟨Nat.cast_le.mp (le_of_mul_le_mul_right (one.trans many) pos), up, ?_, ?_⟩
  · have down : hi k ≤ (r.count n k a + 1) * r.charge n a :=
      (div_le_iff₀ pos).mp (Nat.lt_floor_add_one _).le
    have h := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg (r.count n k a))
    have h' := mul_le_mul_of_nonneg_left one (reserve_pos k).le
    have e : 2 * reserve k = hi k - lo k := by unfold reserve; ring
    linear_combination h + h' + down + small + e
  · rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans up

end Shape

namespace Zoom
variable (z : Zoom g n a)

structure Ample (c : ℝ) (k : ℕ) : Prop extends z.OK c where
  cheap : 12 * strata n * z.depth ≤ reserve k
  broad : 20 ≤ reserve k * (strata n * z.band)
  seats : 1 ≤ T g n * (z.depth / B n)

lemma OK.band_le {z : Zoom g n a} (hz : z.OK c) : z.band ≤ 1 := by
  by_cases ha : a = 0
  · exact (hz.region ha).1.trans
      (div_le_self zero_le_one (by exact_mod_cast N_pos _))
  · exact (hz.jet ha).1.le

variable {z}

namespace OK
variable (hz : z.OK c)
include hz

lemma width_le {s : Stamp g n a} (h : s.OK) : (z.shape s).width ≤ 2 := by
  have m := sub_le_sub (hz.x_mono.monotone h.right)
    (hz.x_mono.monotone s.left.zero_le)
  rw [x_end, x_zero, add_sub_cancel_left] at m
  refine m.trans ?_
  unfold spread
  split <;> linarith [hz.band_le]

lemma charge {s : Stamp g n a} (h : s.OK) :
    (z.shape s).charge n a ∈ Set.Icc (strata n * (z.shape s).area)
      (strata n * (z.shape s).area + 10 * (z.shape s).height) := by
  have pos : 0 ≤ (z.shape s).height := hz.y_nonneg _
  rw [Shape.area]
  cases a using Fin.cases with
  | zero =>
    change (strata n * (z.shape s).width + 10) * _ ∈ _
    rw [add_mul, mul_assoc]
    exact ⟨le_add_of_nonneg_right (by positivity),le_rfl⟩
  | succ i =>
    rw [hz.width_one h, one_mul]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

lemma menu_height (d : Menu n) : z.depth / B n ≤ (z.shape (d.stamp a)).height := by
  refine le_trans ?_ (hz.y_mono.monotone
    (Nat.le_mul_of_pos_right (chunk g n) (Nat.succ_pos d.2.val)))
  apply le_of_eq
  rw [y, dy, chunk_cast]
  have := M_pos' g n
  field_simp

lemma menu_width (d : Menu n) : z.band ≤ (z.shape (d.stamp a)).width * 2 := by
  cases a using Fin.cases with
  | succ i =>
    rw [hz.width_one (d.ok _)]
    linarith [hz.band_le]
  | zero =>
    have : (2 : ℝ) ≤ B n := by exact_mod_cast (by have := d.1.isLt; omega : 2 ≤ B n)
    rw [width, dx, colspan_zero, mul_assoc]
    nth_rw 1 [← div_mul_cancel₀ z.band (M_pos' g n).ne']
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hz.band_pos.le (M_pos' ..).le)
    simp only [Menu.stamp, core_right_cast, core_left_cast]
    have q : 1 / (B n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linear_combination 2 * mul_le_mul_of_nonneg_right q (M_pos' g n).le

end OK

namespace Ample
variable (h : z.Ample c k)
include h

lemma small {s : Stamp g n a} (hs : s.OK) : (z.shape s).charge n a ≤ reserve k := by
  refine (h.toOK.charge hs).2.trans (le_trans ?_ h.cheap)
  rw [Shape.area, ← mul_assoc, ← add_mul]
  have q : 1 ≤ strata n := one_le_pow₀ (by exact_mod_cast N_pos _)
  apply mul_le_mul _ (h.toOK.y_le hs.top) (h.toOK.y_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (h.toOK.width_le hs) (strata_pos n).le]

lemma staffed (d : Menu n) : (z.shape (d.stamp a)).Staffed n k a := by
  let r := z.shape (d.stamp a)
  have hs := d.ok a
  obtain ⟨cl,cu⟩ := h.toOK.charge hs
  have w : 10 ≤ reserve k * (strata n * r.width) := by
    have q := h.broad.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.toOK.menu_width d) (strata_pos n).le) (reserve_pos k).le)
    linear_combination q / 2
  have ht : 0 ≤ r.height := h.toOK.y_nonneg _
  have gap : 10 * r.height ≤ reserve k * r.charge n a :=
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right w ht
      _ = reserve k * (strata n * r.area) := by rw [Shape.area, mul_assoc, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left cl (reserve_pos k).le
  have pos : 0 ≤ r.charge n a :=
    le_trans (mul_nonneg (strata_pos n).le (h.toOK.area_nonneg hs)) cl
  have ge : r.height ≤ r.charge n a :=
    (le_mul_of_one_le_left ht (by norm_num : (1 : ℝ) ≤ 10)).trans
      (gap.trans (mul_le_of_le_one_left pos ((reserve_le k).trans (hi_le k))))
  refine Shape.staffed
    (h.seats.trans (mul_le_mul_of_nonneg_left ((h.toOK.menu_height d).trans ge)
      (T_pos' ..).le)) (h.small hs) cl ?_
  exact (sub_le_iff_le_add'.mpr cu).trans gap

end Ample
end Zoom
end OAI.NumberTheory.Langlands.Search.Tile
