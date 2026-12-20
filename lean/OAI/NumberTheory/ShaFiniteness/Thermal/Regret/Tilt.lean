module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Cell

/-!
## Comparing adjacent scales via tilted regret

Double the root response scale (but keep endpoint responses fixed).
Bias the corresponding tests by shifting the threshold forward
on each cell by θ times that slot's score. Such shifts will be
implemented by shearing. Here we prove the two simultaneous upper
bounds on the sum of biased cells. The comparison from the smaller
scale is pointwise in slots; from the larger it uses radial monotonicity
and an exercise inequality summed across slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame

private lemma walk {k : ℕ} (g : Fin k → Fin (k+1) → ℝ)
    (anti : ∀ j, Antitone (fun i => g i j)) (lo : ∀ i, g i 0 ≤ 0)
    (hi : ∀ i, 0 ≤ g i (Fin.last _)) :
    0 ≤ ∑ i, (g i i.succ - g i i.castSucc) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_sub_distrib, sub_nonneg, Fin.sum_univ_succ, Fin.sum_univ_castSucc
      (fun i : Fin (k+1) => g i i.succ), add_comm _ (∑ _, _)]
    exact add_le_add
      (Finset.sum_le_sum (fun i _ => anti _ Fin.castSucc_lt_succ.le))
      ((lo _).trans (hi _))

open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ) {c : ℝ}

def tilted (c z : ℝ) (x : r.Tan) :=
  ∑ j : D.Slot, r.cell n c 2 j (z + θ p * D.score j) x

lemma tilted_lower_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ r.Q n c 1 z x := by
  rw [tilted, ← sum_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub : ((r.pane n j).slice x).snd ≤ r.strike n none (D.score j) :=
    (r.pane_snd n j) ▸ inf_le_right
  rw [cell, cell, D.localZ_shift, d_Q, d_Q, one_mul c]
  have := θ_pos p
  linear_combination θ p * r.double_on n none hc (D.score j) ((r.pane n j).slice x) sub

private def gapFn (c s : ℝ) (x y : r.Tan) :=
  (r.tails n (2*c) s y - r.tails n (2*c) s (x ⊓ y)) +
    (r.voices n c (x ⊓ y) - r.voices n (2*c) (x ⊓ y))

private lemma gapFn_inc (c s x) (I : Seg r.Tan) :
    I.d (r.gapFn n c s x) = (I.d (r.tails n (2*c) s) - (I.slice x).d (r.tails n (2*c) s)) +
      ((I.slice x).d (r.voices n c) - (I.slice x).d (r.voices n (2*c))) := by
  simp only [Seg.d, gapFn, Seg.slice, Seg.mk_snd, Seg.mk_fst]
  ring

private lemma gapFn_sum (hc : 0 < c) (z x) :
    0 ≤ ∑ j, (r.pane n j).d (r.gapFn n c (D.localZ 1 z j) x) := by
  have hp : 0 < 2*c := by positivity
  refine walk (fun j k => r.gapFn n c (D.localZ 1 z j) x (r.wall n k)) ?_ ?_ ?_
  · intro k i j h
    exact add_le_add_left (r.tails_anti n hp (D.localZ_mono z h)
      (Seg.mk (show x ⊓ r.wall n k ≤ _ from inf_le_right))) _
  · intro j
    simp [gapFn]
  · intro j
    exact add_nonneg
      (sub_nonneg.mpr (r.tails_mono n hp _ inf_le_right))
      (sub_nonneg.mpr (r.voices_double n hc _))

lemma tilted_upper_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ 2 * r.Q n (2*c) 1 z x := by
  have hp : 0 < 2*c := by positivity
  have := ρ_pos p
  rw [tilted, ← sum_cell, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (mul_nonneg this.le (r.gapFn_sum n hc z x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [gapFn_inc, r.pane_tails n hp, cell, cell, d_Q, d_Q, one_mul (2*c), D.localZ_shift]
  linear_combination ρ p * r.tails_dominates n hp (D.localZ 1 z j) ((r.pane n j).slice x) +
    ((r.pane n j).slice x).d (r.ν none) * D.localZ_eq 1 z j

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
