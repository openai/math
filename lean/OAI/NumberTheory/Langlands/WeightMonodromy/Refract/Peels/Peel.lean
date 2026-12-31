module

public import OAI.NumberTheory.Langlands.BTEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-!
# Distances between two linear readings

The metric part of the argument of `two:p:binary`, in any BT lattice.
Our readings will be paths: changing the temperature from η to u peels off the
bottom η − u units and moves the rest down, without going below the floor (`Peels`).
Linearity of length then gives the *other* compatibility (`clip`): keeping
just the bottom u units gives that same reading at u. Applied to a second path,
this makes directed gaps between the readings at η, with an offset, visible via
join lengths at smaller temperatures. We integrate those gaps just as in the
manuscript; the formula here is passed on as-is in join terms (rather than
trading that length back to a meet).

Paths are given on [0,∞); length linearity may be limited to some
temperature interval [0,η].
-/

public section

open Set MeasureTheory
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

structure Peels (o : X) (x : ℝ → X) : Prop where
  ground : rk o = 0
  low {u : ℝ} (hu : 0 ≤ u) : o ≤ x u
  high {u : ℝ} (hu : 0 ≤ u) : x u ≤ shift o u
  peel {u η : ℝ} (hu : u ∈ Icc 0 η) : shift (x η) (-(η - u)) ⊔ o = x u

namespace Peels

variable {o : X} {x y : ℝ → X} {a b u η : ℝ}

theorem floor (ho : rk o = 0) : Peels o (fun _ => o) where
  ground := ho
  low _ := le_rfl
  high hu := le_shift _ hu
  peel hu := sup_eq_right.mpr (shift_le _ (neg_nonpos.mpr (sub_nonneg.mpr hu.2)))

theorem mono (hx : Peels o x) (hu : u ∈ Icc 0 η) : x u ≤ x η := by
  rw [← hx.peel hu]
  exact sup_le (shift_le _ (neg_nonpos.mpr (sub_nonneg.mpr hu.2))) (hx.low (hu.1.trans hu.2))

theorem rank_integrable (hx : Peels o x) (hη : 0 ≤ η) :
    IntervalIntegrable (fun u => rk (x u)) volume 0 η := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le hη]
  exact fun _ hu _ _ huv => rk_mono (hx.mono ⟨hu.1, huv⟩)

theorem defect (hx : Peels o x) {z : X} (hz : o ≤ z) (hu : u ∈ Icc 0 η) :
    gap (x η) (shift z (η - u)) = gap (x u) z := by
  rw [gap_shift_right, gap_eq, gap_eq, ← hx.peel hu, sup_assoc, sup_eq_right.mpr hz]

theorem clip_loss (hx : Peels o x) (hu : u ∈ Icc 0 η) :
    rk (x η) - rk (x η ⊓ shift o u) = rk (x (η - u)) := by
  have hv : η - u ∈ Icc 0 η := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have h := hx.defect le_rfl hv
  rw [sub_sub_cancel, gap, gap, inf_eq_right.mpr (hx.low hv.1), hx.ground, sub_zero] at h
  exact h

/-- Temperature filtration bound: clipping at u leaves room for the reading
at u below the clip; the upper slab has the length for the balance v. -/
theorem superadd (hx : Peels o x) {v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    rk (x u) + rk (x v) ≤ rk (x (u + v)) := by
  have h : u ∈ Icc 0 (u + v) := ⟨hu, le_add_of_nonneg_right hv⟩
  have top := hx.clip_loss h
  rw [add_sub_cancel_left] at top
  have bottom := rk_mono (le_inf (hx.mono h) (hx.high hu))
  rw [← le_sub_iff_add_le, ← top, sub_sub_cancel]
  exact bottom

theorem clip (hx : Peels o x) (ha : ∀ v ∈ Icc 0 η, rk (x v) = v * a)
    (hu : u ∈ Icc 0 η) :
    x η ⊓ shift o u = x u := by
  refine Eq.symm (eq_of_le_of_rk_ge (le_inf (hx.mono hu) (hx.high hu.1)) ?_)
  -- The rank lost by clipping is exactly the length at (η-u).
  have hv : η - u ∈ Icc 0 η := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have h := hx.clip_loss hu
  rw [ha _ ⟨hu.1.trans hu.2, le_rfl⟩, ha _ hv, sub_mul] at h
  rw [ha _ hu]
  exact (sub_right_injective h).le

theorem defect_sup (hx : Peels o x) (hy : Peels o y)
    (hb : ∀ v ∈ Icc 0 η, rk (y v) = v * b) (hu : u ∈ Icc 0 η) :
    gap (x η) (shift (y η) (η - u)) = rk (x u ⊔ y u) - u * b := by
  rw [hx.defect (hy.low (hu.1.trans hu.2)) hu, ← hb _ hu, ← gap_eq, ← hy.clip hb hu]
  rw [gap, gap, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans (hx.high hu.1))]

/-- One-sided calculation; only the right-hand path needs length linearity.
`k` is the measured join length (extensions off the interval irrelevant). -/
theorem directed (hx : Peels o x) (hy : Peels o y) (hη : 0 ≤ η)
    (hb : ∀ v ∈ Icc 0 η, rk (y v) = v * b)
    {k : ℝ → ℝ} (hk : ∀ v ∈ Icc 0 η, k v = rk (x v ⊔ y v)) :
    sqGap (x η) (y η) = 2 * (∫ u in (0 : ℝ)..η, k u) - η ^ 2 * b := by
  have stop : x η ≤ shift (y η) η := (hx.high hη).trans (shift_mono (hy.low hη) le_rfl)
  let d := fun s => gap (x η) (shift (y η) s)
  have along : sqGap (x η) (y η) = 2 * ∫ u in (0 : ℝ)..η, d (η - u) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    dsimp only [d]
    rw [← sqGap_sub_shift, sqGap_of_le stop, sub_zero]
  have cont : Continuous d := continuous_gap_shift ..
  have join_integral : (∫ u in (0 : ℝ)..η, k u) = ∫ u in (0 : ℝ)..η, (d (η - u) + u * b) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hη]
    intro u hu
    exact (hk u hu).trans (sub_eq_iff_eq_add.mp (hx.defect_sup hy hb hu).symm)
  rw [along, join_integral, intervalIntegral.integral_add, intervalIntegral.integral_mul_const,
    integral_id]
  · ring
  · exact (cont.comp (continuous_const.sub continuous_id')).intervalIntegrable ..
  · exact (continuous_id'.mul continuous_const).intervalIntegrable ..

variable [MetricSpace X] [BTMetric X]

theorem square (hx : Peels o x) (hy : Peels o y) (hη : 0 ≤ η)
    (ha : ∀ v ∈ Icc 0 η, rk (x v) = v * a)
    (hb : ∀ v ∈ Icc 0 η, rk (y v) = v * b)
    {k : ℝ → ℝ} (hk : ∀ v ∈ Icc 0 η, k v = rk (x v ⊔ y v)) :
    dist (x η) (y η) ^ 2 = 2 * (2 * ∫ u in (0 : ℝ)..η, k u) - η ^ 2 * (a + b) := by
  have hk' : ∀ v ∈ Icc 0 η, k v = rk (y v ⊔ x v) := by
    intro v hv
    rw [hk _ hv, sup_comm]
  rw [dist_eq_d₂, d₂_sq, hx.directed hy hη hb hk, hy.directed hx hη ha hk']
  ring

theorem square_floor (hx : Peels o x) (hη : 0 ≤ η)
    (ha : ∀ v ∈ Icc 0 η, rk (x v) = v * a) :
    dist (x η) o ^ 2 = η ^ 2 * a := by
  have hb : ∀ v ∈ Icc 0 η, rk o = v * 0 := by simp [hx.ground]
  have hk : ∀ v ∈ Icc 0 η, v * a = rk (x v ⊔ o) := by
    intro v hv
    rw [sup_eq_left.mpr (hx.low hv.1), ha _ hv]
  rw [hx.square (floor hx.ground) hη ha hb (k := fun v => v * a) hk,
    intervalIntegral.integral_mul_const, integral_id]
  ring

end Peels
end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
