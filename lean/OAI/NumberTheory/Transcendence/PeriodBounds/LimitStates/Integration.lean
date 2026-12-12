module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Saturation
import Mathlib.Analysis.SumIntegralComparisons

/-!
D8 integration of squared-distance slopes for a local direction.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}
variable [Arena.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

local notation "c" => anchor B X
local notation "A" => algebraMap ℝ (Ht B.U)

variable {l u : ℝ} {x y : Obj B X}

open Topology MeasureTheory intervalIntegral

/-- Lower sum (for an antitone integrand). -/
@[expose] def rightSum (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (T/n) * f (↑(i+1 : ℕ) * (T/n))

/-- Upper sum (for an antitone integrand). -/
@[expose] def leftSum (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (T/n) * f (i * (T/n))

variable {T s t : ℝ}

omit [Digit] [Arena.Facts] in
lemma sums_limit {f : ℝ → ℝ} (p : 0 ≤ T) (hf : AntitoneOn f (Icc 0 T)) :
    Tendsto (leftSum f T) atTop (𝓝 (∫ t in 0..T, f t)) ∧
    Tendsto (rightSum f T) atTop (𝓝 (∫ t in 0..T, f t)) := by
  let r := ∫ t in 0..T, f t
  let d (n : ℕ) := T/n * (f 0 - f T)
  have b : ∀ᶠ n in atTop,
      rightSum f T n ≤ r ∧ r ≤ leftSum f T n ∧
      leftSum f T n - rightSum f T n = d n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    let h := T/n
    have hp : 0 ≤ h := by unfold h; positivity
    have top : n * h = T := mul_div_cancel₀ _ (by positivity)
    have maps (a : ℝ) (ha : a ∈ Icc (0:ℝ) (0+n)) : a*h ∈ Icc 0 T :=
      ⟨mul_nonneg ha.1 hp, (mul_le_mul_of_nonneg_right
        (ha.2.trans_eq (zero_add _)) hp).trans_eq top⟩
    have step : AntitoneOn (fun a => f (a*h)) (Icc (0:ℝ) (0+n)) :=
      fun a ha b hb ab => hf (maps a ha) (maps b hb) (mul_le_mul_of_nonneg_right ab hp)
    have val := smul_integral_comp_mul_right (a := 0) (b := n) f h
    rw [zero_mul, top, smul_eq_mul] at val
    constructor
    · simpa only [zero_add, val, Finset.mul_sum] using!
        mul_le_mul_of_nonneg_left step.sum_le_integral hp
    constructor
    · simpa only [zero_add, val, Finset.mul_sum] using!
        mul_le_mul_of_nonneg_left step.integral_le_sum hp
    · rw [leftSum, rightSum, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun i => h * f (↑i*h)), Nat.cast_zero, zero_mul,
        top, ← mul_sub]
  have lim : Tendsto d atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_const_div_atTop_nhds_zero_nat T).mul_const (f 0 - f T)
  constructor
  · have hi : Tendsto (fun n => r + d n) atTop (𝓝 r) := by simpa using lim.const_add r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      (b.mono fun _ h => h.2.1) (b.mono fun _ h => ?_)
    linear_combination h.1 + h.2.2
  · have lo : Tendsto (fun n => r - d n) atTop (𝓝 r) := by simpa using lim.const_sub r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
      (b.mono fun _ h => ?_) (b.mono fun _ h => h.1)
    linear_combination h.2.1 + h.2.2

/-- Directional finiteness. -/
@[expose] def FiniteDirection (x y : Obj B X) : Prop := ∃ r : ℝ, D x y ≤ A r

lemma FiniteDirection.lift (h : FiniteDirection x y) :
    A (D x y).toReal = D x y := by
  obtain ⟨r,hr⟩ := h
  have p : A 0 ≤ D x y := (map_zero _).trans_le (D_nonneg ..)
  exact (trim_bounded p hr).symm

lemma FiniteDirection.shift (h : FiniteDirection x y) (p : 0 ≤ s) : FiniteDirection (Obj.shift x (-s)) y := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r, le_trans (D_mono_left (shift_le x (neg_nonpos.mpr p)) y) hr⟩

/-- Shifted directional defect. -/
@[expose] def rate (x y : Obj B X) (s : ℝ) := (D (shift x (-s)) y).toReal

lemma anti_rate (h : FiniteDirection x y) : AntitoneOn (rate x y) (Icc 0 T) := by
  intro s hs t ht st
  apply (algebraMap_strictMono (Ht B.U)).le_iff_le.mp
  rw [rate, rate, (h.shift ht.1).lift, (h.shift hs.1).lift]
  exact D_mono_left (shift_mono_right x (neg_le_neg st)) y

lemma integrable_rate (h : FiniteDirection x y) (p : 0 ≤ T) :
    IntervalIntegrable (rate x y) volume 0 T :=
  AntitoneOn.intervalIntegrable (by rw [uIcc_of_le p]; exact anti_rate h)

/-- Slide and take the join with y. -/
@[expose] def melt (x y : Obj B X) (s : ℝ) := y ⊔ shift x (-s)

lemma melt_zero (x y : Obj B X) : melt x y 0 = x ⊔ y := by
  rw [melt, neg_zero, shift_zero, sup_comm]

lemma melt_end (k : x ≤ shift y T) : melt x y T = y :=
  sup_eq_left.mpr (le_shift_iff.mp k)

lemma melt_add (x y : Obj B X) (s : ℝ) (p : 0 ≤ t) :
    melt (melt x y s) y t = melt x y (s+t) := by
  unfold melt
  rw [shift_sup, ← sup_assoc, sup_eq_left.mpr (shift_le y (neg_nonpos.mpr p)),
    shift_shift, neg_add]

lemma D_melt (x y : Obj B X) (s : ℝ) : D (melt x y s) y = D (shift x (-s)) y := by
  rw [melt, sup_comm, D_sup_left_of_le (le_refl y)]

lemma melt_step (x y : Obj B X) (s : ℝ) (p : 0 ≤ t) :
    sq y (melt x y s) - sq y (melt x y (s+t)) ∈
      Icc (2 * A t * D (shift x (-(s+t))) y)
        (2 * A t * D (shift x (-s)) y) := by
  rw [← D_melt, ← D_melt, ← melt_add x y _ p]
  exact slope' (show y ≤ melt x y s from le_sup_left) p

lemma sum_melt (hx : FiniteDirection x y) (p : 0 ≤ T) (k : x ≤ shift y T)
    (n : ℕ) (hn : 0 < n) :
    sq y (x ⊔ y) ∈ Icc (A (2 * rightSum (rate x y) T n)) (A (2 * leftSum (rate x y) T n)) := by
  let h := T/n
  have hp : 0 ≤ h := by unfold h; positivity
  have top : n * h = T := mul_div_cancel₀ _ (by positivity)
  have telesc : ∑ i ∈ Finset.range n, (sq y (melt x y (i*h)) -
        sq y (melt x y (↑(i+1 : ℕ)*h))) = sq y (x ⊔ y) := by
    rw [Finset.sum_range_sub' (fun i => sq y (melt x y (i*h))), Nat.cast_zero,
      zero_mul, melt_zero, top, melt_end k, sq_self, sub_zero]
  rw [← telesc]
  constructor
  · rw [rightSum, Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_mul, map_ofNat, map_mul, ← mul_assoc, rate,
      (hx.shift (s := ↑(i+1:ℕ)*h) (by positivity)).lift,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (melt_step x y _ hp).1
  · rw [leftSum, Finset.mul_sum, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_mul, map_ofNat, map_mul, ← mul_assoc, rate,
      (hx.shift (s := i*h) (by positivity)).lift,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (melt_step x y _ hp).2

lemma integral_edge (hx : FiniteDirection x y) (p : 0 ≤ T) (k : x ≤ shift y T) :
    sq y (x ⊔ y) = A (2 * ∫ s in 0..T, rate x y s) := by
  have bounds := sum_melt hx p k
  have lift : sq y (x ⊔ y) = A (sq y (x ⊔ y)).toReal :=
    trim_bounded (bounds 1 one_pos).1 (bounds 1 one_pos).2
  rw [lift] at bounds ⊢
  refine congrArg A ?_
  have ord := algebraMap_strictMono (α := ℝ) (Ht B.U)
  obtain ⟨L,R⟩ := sums_limit p (anti_rate hx)
  exact le_antisymm
    (ge_of_tendsto (L.const_mul 2)
      ((eventually_gt_atTop 0).mono fun n hn => ord.le_iff_le.mp (bounds n hn).2))
    (le_of_tendsto (R.const_mul 2)
      ((eventually_gt_atTop 0).mono fun n hn => ord.le_iff_le.mp (bounds n hn).1))

/-- Locality relation (D8). -/
@[expose] def Neighbor (x y : Obj B X) : Prop := FiniteDirection x y ∧ FiniteDirection y x

lemma integral_formula (h : Neighbor x y) (p : 0 ≤ T)
    (k : x ≤ shift y T) (k' : y ≤ shift x T) :
    sq x y = A (2 * ∫ s in 0..T, rate x y s + rate y x s) := by
  rw [integral_add (integrable_rate h.1 p) (integrable_rate h.2 p), mul_add, map_add,
    ← integral_edge h.1 p k, ← integral_edge h.2 p k', sq_via_sup x y, sup_comm, add_comm]

lemma Neighbor.integral (h : Neighbor x y) (hx : Band l u x) (hy : Band l u y) :
    sq x y = A (2 * ∫ s in 0..(u-l), rate x y s + rate y x s) :=
  integral_formula h (sub_nonneg.mpr hx.ordered) (hy.span hx) (hx.span hy)

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Obj
