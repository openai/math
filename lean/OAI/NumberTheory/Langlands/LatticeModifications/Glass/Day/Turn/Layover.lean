module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Matins
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Flightplan
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lag

/-!
# Enough margin for a flight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Turn

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

open Role

variable {d : Day Z ι} (t : d.Turn) {a : ℝ}
  (ha : a ∈ Set.Icc 0 (1-d.Q.ε)) (k : Z)

def crossing :
    Course ι (d.step k) (t.base a) (t.base a + t.lag k)
      d.book.H d.book.E where
  γ i := d.z⁻¹ * t.packet.v (k, i)
  u := d.z⁻¹ * t.packet.a
  δ := d.z⁻¹ * t.timing.R
  shape _ := mul_nonneg (inv_pos.mpr d.depth).le (t.packet.nonneg _)
  u_pos := mul_pos (inv_pos.mpr d.depth) t.packet.pos
  δ_pos := mul_pos (inv_pos.mpr d.depth) t.timing.r_pos
  center := t.base_nonneg ha.1
  BT := le_add_of_nonneg_right (t.lag_pos k).le
  TH := (t.fits_lag ha.2 k).trans t.top_le
  safe := by linarith [d.book.HE, t.lag_pos k]

private lemma hop {g} (hg : 0 < g) :
    d.step k + ((d.c/g)*t.lag k)/(t.ratio g) =
      d.step k * (1 + (d.c/(d.α*t.packet.a))*t.timing.L) := by
  rw [mul_add, mul_one]
  congr 1
  change _ = (d.z*d.w*d.beat k) * _
  have hz : 0 < d.z := d.depth
  have hx := d.ap
  have hp := t.packet.pos
  unfold lag ratio
  field_simp

private lemma pull (x z : ℝ) :
    d.z⁻¹ * x * (d.step k * z) = d.w * ((x*z) * d.beat k) := by
  change _ * ((d.z*d.w*d.beat k) * z) = _
  have hz : 0 < d.z := d.depth
  field_simp

lemma safe {g} (hg : 0 < g) :
    (t.crossing ha k).Enough (t.ratio g) (d.book.far g) := by
  have x := div_pos d.cp hg
  have V : 0 < d.toFestival.bumper*d.through :=
    mul_pos (zero_lt_one.trans d.thick) d.through_pos
  refine ⟨t.ratio_pos hg, _, mul_pos x (t.lag_pos k), ?_, within_lag (t.lag_pos k) V x, ?_⟩
  · have lag : t.lag k ≤ d.through :=
      (le_add_of_nonneg_left (t.base_nonneg ha.1)).trans
        ((t.fits_lag ha.2 k).trans t.top_le)
    exact mul_lt_mul_of_pos_left (lag.trans_lt
      (lt_mul_of_one_lt_left d.through_pos d.thick)) x
  · rw [t.hop k hg]
    dsimp only [crossing]
    rw [add_assoc]
    apply add_lt_add_right
    have one := pull (d := d) k t.timing.R 1
    simp only [mul_one] at one
    rw [one, mul_left_comm (Fintype.card ι + (1:ℝ)) d.z⁻¹,
      ← mul_add, pull, ← mul_add, ← add_mul]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right t.timing.pay (t.timing.beat_pos k)) d.wp

private lemma pull_one (x : ℝ) :
    d.z⁻¹ * x * d.step k = d.w * (x*d.beat k) := by
  simpa using pull (d := d) k x 1

lemma rise :
    (t.crossing ha k).rises = t.base (a + t.timing.R*d.beat k) := by
  rw [base_add, Course.rises]
  dsimp only [crossing]
  rw [pull_one]

lemma paid (s : Stroke ι) :
    rent (t.crossing ha k) s =
      t.base (a + Timing.gain t.packet d.beat (k, s)) := by
  rw [Timing.gain_here, mul_comm (d.beat k), base_add]
  match s with
  | none => simp [Timing.dial, rent]
  | some (some i) =>
    change _ + d.step k * (d.z⁻¹ * t.packet.v (k, i)) = _
    rw [mul_comm (d.step k), pull_one]
    rfl
  | some none =>
    simp only [rent, Timing.dial, Option.elim, Course.below, crossing]
    rw [← Finset.mul_sum, ← mul_add, mul_comm (d.step k), pull_one]
    rw [neg_mul, mul_neg, sub_eq_add_neg]

lemma on_time :
    (t.crossing ha k).rises ≤ t.top := by
  rw [t.rise]
  exact t.fits ha.2 ((mul_le_mul_of_nonneg_right t.timing.order
    (t.timing.beat_pos k).le).trans (t.timing.ends k))

def plan : Flightplan ι d.step d.book t.ratio where
  B := t.base a
  T k := t.base a + t.lag k
  price s := t.base (a + Timing.gain t.packet d.beat s)
  path := t.crossing ha
  cover k s := (t.paid ha k s).le
  fit k s := by
    refine (t.fits ha.2 ?_).trans t.top_le
    rw [Timing.gain_here, mul_comm]
    exact (mul_le_mul_of_nonneg_right (t.timing.dial_le ..)
      (t.timing.beat_pos k).le).trans (t.timing.ends k)
  rises k := (t.on_time ha k).trans t.top_le
  order k j lt := by
    rw [t.rise, lag, ← base_add]
    exact t.base_mono (add_le_add_right (t.timing.splice k j lt) _)
  safe k _ _ hg := t.safe ha k hg

lemma allows : (t.plan ha).Allows (t.base (a+t.timing.step)) t.top where
  start := (t.fits ha.2 t.timing.small).trans t.top_le
  stop := t.top_le
  early k := by
    change _ ≤ (t.crossing ha k).rises
    rw [t.rise]
    exact t.base_mono (add_le_add_right (t.timing.step_le k) _)
  late k := t.fits_lag ha.2 k

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Turn
