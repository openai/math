module

public import OAI.NumberTheory.Langlands.TangentAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Toll

import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.GaussianPair.Chernoff

/-!
# Two-sided pricing by residue tails

Here `f` stands for restriction of a lattice to a generic cut.

* Displacement tail is given by a clipped atom.
* Thus restricted tail is bounded by rank of meet of two residue cuts,
  if the cut is above-threshold for an auxiliary displacement.
* Hence Chernoff prices on Gaussian geometries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Geometry.Langlands Probability.Langlands
open Filter Topology Set _root_.MeasureTheory

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]

theorem threshold_atom (x y : X) (t : ℝ) :
    Tendsto (fun r => gap (shift y (-t) ⊓ x) (shift x (-r)) / r) (𝓝[>] 0)
      (𝓝 ((displacement x y).real (Ici t))) := by
  have h := (callSecants_callPayoff (integrable_displacement x y)).left t
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have s : Tendsto (fun r => t - r) (𝓝[>] 0) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 0)).const_sub t))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_lt_self t hr
  have a := (h.comp s).neg
  rw [neg_neg] at a
  refine a.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : gap (shift y (-t) ⊓ x) (shift x (-r)) =
      gap (shift y (-t)) (shift x (-r)) - gap (shift y (-t)) x := by
    have := shift_le x (neg_nonpos.mpr (show 0 < r from hr).le)
    unfold gap
    rw [inf_assoc, inf_eq_right.mpr this]
    ring
  simp only [Function.comp_apply, slope_def_field, callPayoff_displacement, he,
    gap_shift_left, shift_shift, neg_neg]
  rw [show -r + t = t - r by ring, show t - r - t = -r by ring, div_neg, neg_neg]

structure SliceMap (f : X → Y) : Prop where
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  shift (x t) : f (shift x t) = shift (f x) t
  gap (x y) : gap (f x) (f y) ≤ gap x y

variable {R : Type*} [CompleteLattice R] [Ranked R]
  {o : X} (D : Resid o R) {f : X → Y}

theorem tail_slice (h : SliceMap f) {z : X} {q : ℝ}
    (hq : shift (f o) q ≤ f z) (y : X) (t : ℝ) :
    (displacement (f o) (f y)).real (Ici t) ≤
      rk ((D.log y).ge t ⊓ (D.log z).ge q) := by
  let A : Iic o := ⟨shift y (-t) ⊓ o ⊓ shift z (-q), inf_le_left.trans inf_le_right⟩
  have a : f A = shift (f y) (-t) ⊓ f o := by
    simp only [A, h.inf, h.shift]
    refine inf_eq_left.mpr (inf_le_right.trans ?_)
    have := shift_mono_left (-q) hq
    simpa using this
  refine le_trans (b := rk (D.image A)) ?_ ?_
  · rw [D.image_eq, D.rk_log]
    refine le_of_tendsto_of_tendsto (threshold_atom ..) (threshold_atom ..) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [neg_zero, shift_zero, inf_eq_left.mpr A.property, ← a, ← h.shift]
    exact div_le_div_of_nonneg_right (h.gap ..) (show 0 < r from hr).le
  rw [D.ge_log, D.ge_log]
  apply rk_mono
  exact le_inf (D.mono_image (show A.val ≤ _ from le_inf A.property
    (inf_le_left.trans inf_le_left))) (D.mono_image (show A.val ≤ _ from le_inf A.property
    inf_le_right))

variable [MetricSpace X] [CutOK R]
  {S : Set X}

theorem tail_fare (h : SliceMap f) {z : X} {q : ℝ}
    (hq : shift (f o) q ≤ f z) (hD : D.Good) (hs : GaussianStates S)
    (ho : o ∈ S) (hz : z ∈ S) {y : X} (hy : y ∈ S)
    (s : ℝ) {c : ℝ} (hc : 0 < c) :
    gap (f y) (shift (f o) s) ≤
      toll ((dist o z)^2 / 2 - q) (s - (D.log y).pair (D.log z)) (dist o y) c / c := by
  rw [← callPayoff_displacement]
  refine call_le_toll _ hc (fun t => ?_) _
  refine (tail_slice D h hq ..).trans ?_
  refine ((hD.gaussianPair hs ho hy hz).chernoff_inf _ _ hc.le zero_le_one).trans_eq ?_
  unfold toll
  congr 1
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
