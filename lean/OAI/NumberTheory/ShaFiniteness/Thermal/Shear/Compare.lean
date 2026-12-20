module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Tilt
public import OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Weave

/-!
## Simultaneous comparison via shear
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) {c a : ℝ}

lemma Q_sorts (hc : 0 < c) (ha : 0 < a) : Sorts (r.ν none) (r.Q n c a) where
  nn := r.Q_nn n hc ha
  cont := r.Q_cont n c a
  sub := r.Q_sub n hc ha
  slope := by intros; unfold Q; ring
  low := by
    filter_upwards [eventually_all.mpr fun w => eventually_le_atBot (D.switch a w)] with z hz
    have e : r.call a z = r.E (fun w => D.switch a w - z) :=
      r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz w))
    rw [r.Q_top n hc ha, e, Read.sub, E_switch, E_const]
    ring
  high := by
    filter_upwards [eventually_all.mpr fun w => eventually_ge_atTop (D.switch a w)] with z hz
    rw [Q_bot]
    exact (r.E.congr fun w => max_eq_right (sub_nonpos.mpr (hz w))).trans r.E.zero

variable (X : Track r.Tan)

lemma cell_zero (hc : 0 < c) (ha : 0 < a) (j z x) (h : r.Q n c a z x = 0) :
    r.cell n c a j z x = 0 := by
  rw [← sum_cell, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => r.cell_nn n hc ha _ z x)] at h
  exact h _ (Finset.mem_univ _)

lemma int_cell (hc : 0 < c) (ha : 0 < a) (j) :
    Integrable fun z => r.cell n c a j z (X z) :=
  X.integrable (r.cell_cont n c a j)
    ((r.Q_sorts n hc ha).low.mono fun _ => r.cell_zero n hc ha _ _ _)
    ((r.Q_sorts n hc ha).high.mono fun _ => r.cell_zero n hc ha _ _ _)

def loom : Loom r.Tan D.count where
  wall := r.wall n
  mono := r.wall_mono n
  zero := r.wall_zero n
  last := r.wall_last n
  shift j := θ p * D.score j
  anti _ _ h := mul_le_mul_of_nonneg_left (D.score_anti.antitone h) (θ_pos p).le

abbrev shear := (r.loom n).shear X

lemma shear_error : error (r.ν none) X (r.shear n X) ≤ 2 * (θ p * M p) := by
  have h : ∀ j, |(r.loom n).shift j| ≤ θ p * M p := by
    intro j
    change |θ p * D.score j| ≤ _
    rw [abs_mul, abs_of_pos (θ_pos p)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (D.R_bound (j,j))) (θ_pos p).le
  simpa using (r.loom n).shear_error X (r.ν none) (mul_pos (θ_pos p) (M_pos p)).le h

private def tile (c : ℝ) (j : D.Slot) (z) :=
  r.cell n c 2 j (z+(r.loom n).shift j) (X z)

private lemma int_tile (hc : 0 < c) (j) : Integrable (r.tile n X c j) := by
  let b := (r.loom n).shift j
  simpa using! (r.int_cell n (X.later (-b)) hc two_pos j).comp_add_right b

lemma int_tilted (hc : 0 < c) : Integrable (fun z => r.tilted n c z (X z)) :=
  integrable_finsetSum _ fun _ _ => r.int_tile n X hc _

private lemma charge (hc : 0 < c) (z) :
    r.Q n c 2 z (r.shear n X z) ≤
      ∑ j, r.tile n X c j (z + -(r.loom n).shift j) := by
  unfold tile
  simp only [neg_add_cancel_right, cell, Finset.sum_add_distrib, sum_ribbon]
  rw [← Q_bot (n := n) (c := c), ← sub_le_iff_le_add]
  exact (r.loom n).charge _ ((r.loom n).thread_anti X z) (r.Q_sub n hc two_pos z)

def loss (c a : ℝ) := ∫ z, r.Q n c a z (X z)

lemma shear_cost (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ ∫ z, r.tilted n c z (X z) := by
  change _ ≤ ∫ z, ∑ j, r.tile n X c j z
  apply (integral_mono ((r.Q_sorts n hc two_pos).integrable _)
    (integrable_finsetSum _ fun j _ =>
      (r.int_tile n X hc j).comp_add_right _) (r.charge n X hc)).trans_eq
  rw [integral_finsetSum _ (fun j _ => (r.int_tile n X hc j).comp_add_right _),
      integral_finsetSum _ (fun j _ => r.int_tile n X hc j)]
  simp only [integral_add_right_eq_self]

lemma shear_small (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ r.loss n X c 1 :=
  (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    ((r.Q_sorts n hc one_pos).integrable X) fun _ => r.tilted_lower_scale n hc ..)

lemma shear_large (hc : 0 < c) :
    r.loss n (r.shear n X) c 2 ≤ 2 * r.loss n X (2*c) 1 := by
  rw [loss, loss, ← integral_const_mul]
  exact (r.shear_cost n X hc).trans (integral_mono (r.int_tilted n X hc)
    (((r.Q_sorts n (mul_pos two_pos hc) one_pos).integrable X).const_mul 2)
    fun _ => r.tilted_upper_scale n hc ..)

/-- Sorting at doubled-root scale compares two tracks trained at adjacent scales. -/
lemma adjacent (Y) (hc : 0 < c) {t} (ht : 0 < t) :
    error (r.ν none) (r.shear n X) (r.shear n Y) ≤
      2*t + (2/t) * (2 * r.loss n X (2*c) 1 + r.loss n Y c 1) := by
  apply ((r.Q_sorts n hc two_pos).bound _ _ ht).trans
  rw [ν_total, ν_bot, sub_zero, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (r.shear_large n X hc) (r.shear_small n Y hc)) (by positivity)) _

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
