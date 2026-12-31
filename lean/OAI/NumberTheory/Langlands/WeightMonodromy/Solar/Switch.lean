module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# The two-by-two switch inequality over a gap

Part of the detector. This file is the
purely numerical side; we include a uniform perturbation lemma so
that one can work with corner bounds on representative finite tensors
and widths without needing convergence of the detector prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Real Filter Topology

/-- A necessary inequality between bounds on corner prices at two gaps.

* Far gap (soft width w): bounds [[≥ -δ, ≤ a], [*, ≥ x]].
* Near gap (soft width u ≤ w; first column width p ≤ u):
  bounds [[≤ δ, ≤ c], [≤ b, ≤ c]].

Using powers n, we may shift the second row by -nz, second column
by -nt. Price of diagonal far (after clearing top-right) is bounded
via soft sums of near prices (plus top-right cancellation). -/
def Switch (w u p δ a b c x : ℝ) : Prop :=
  ∀ (z t : ℝ) (n : ℕ), n ≠ 0 →
    exp (-δ / w) ^ n + exp ((x - z - t) / w) ^ n ≤
      exp (δ / p) ^ n + exp ((b - z) / p) ^ n +
      exp ((c - t) / u) ^ n + exp ((c - z - t) / u) ^ n + exp ((a - t) / w) ^ n

namespace Switch

variable {w u p δ a b c x : ℝ}

theorem mono (h : Switch w u p δ a b c x) {y : ℝ} (hy : y ≤ x) (hw : 0 ≤ w) :
    Switch w u p δ a b c y := by
  intro z t n hn
  refine le_trans ?_ (h z t n hn)
  gcongr

/-- Bound at exact calibration of the top-left corner. -/
theorem bound (h : Switch w u p 0 a b c x)
    (hu : 0 < u) (hp : 0 < p) (hw : u < w) {top : ℝ}
    (ha : a ≤ c) (ht : 0 ≤ top) (hb : b ≤ top) :
    x ≤ a + b + p * ((c - a + (top - b)) / (w - u)) := by
  let r := (c - a + (top - b)) / (w - u)
  let z := b + p * r
  let t := a + w * r
  have hw' := hu.trans hw
  have hr : 0 ≤ r := div_nonneg (add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (sub_pos.mpr hw).le
  have hr' : r * (w - u) = c - a + (top - b) :=
    div_mul_cancel₀ _ (sub_pos.mpr hw).ne'
  let fee := (x - z - t) / w
  have ub (n : ℕ) (hn : n ≠ 0) : exp fee ^ n ≤ 4 * exp (-r) ^ n := by
    have g (j k : ℝ) (hk : 0 < k) (hj : j ≤ -r * k) :
        exp (j / k) ^ n ≤ exp (-r) ^ n :=
      pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr ((div_le_iff₀ hk).mpr hj)) n
    specialize h z t n hn
    simp only [neg_zero, zero_div, exp_zero, one_pow] at h
    dsimp only [fee]
    linear_combination h + g (b - z) _ hp (by unfold z; exact le_of_eq (by ring)) +
      g (c - t) _ hu (by unfold t; linear_combination hb - hr') +
      g (c - z - t) _ hu (by unfold z t; linear_combination ht - hr' + mul_nonneg hp.le hr) +
      g (a - t) _ hw' (by unfold t; exact le_of_eq (by ring))
  have : fee ≤ -r := by
    by_contra! gt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt 4
      ((one_lt_div (exp_pos _)).mpr (exp_lt_exp.mpr gt))
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    rw [div_pow, lt_div_iff₀ (pow_pos (exp_pos _) _)] at hn
    exact not_lt_of_ge (ub n hn0) hn
  change x ≤ a + b + p * r
  dsimp only [fee, z, t] at this
  linear_combination (div_le_iff₀ hw').mp this

theorem closed {ι : Type} {l : Filter ι} [l.NeBot] {W U P D A B C X : ι → ℝ}
    (hw : 0 < w) (hu : 0 < u) (hp : 0 < p)
    (hW : Tendsto W l (𝓝 w)) (hU : Tendsto U l (𝓝 u)) (hP : Tendsto P l (𝓝 p))
    (hD : Tendsto D l (𝓝 δ)) (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hC : Tendsto C l (𝓝 c)) (hX : Tendsto X l (𝓝 x))
    (h : ∀ᶠ i in l, Switch (W i) (U i) (P i) (D i) (A i) (B i) (C i) (X i)) :
    Switch w u p δ a b c x := by
  intro z t n hn
  apply le_of_tendsto_of_tendsto _ _ (h.mono fun i hi => hi z t n hn)
  · exact ((hD.neg.div hW hw.ne').rexp.pow n).add
      ((((hX.sub_const z).sub_const t).div hW hw.ne').rexp.pow n)
  · exact ((((hD.div hP hp.ne').rexp.pow n).add
        (((hB.sub_const z).div hP hp.ne').rexp.pow n) |>.add
        (((hC.sub_const t).div hU hu.ne').rexp.pow n) |>.add
        ((((hC.sub_const z).sub_const t).div hU hu.ne').rexp.pow n))).add
        (((hA.sub_const t).div hW hw.ne').rexp.pow n)

/-- Uniformly robust under perturbations. The lower parameter keeps
the uncontrolled seam-corner bound in a compact interval. -/
theorem robust (hu : 0 < u) (hp : 0 < p) (hw : u < w)
    (ha : a ≤ c) {top ε : ℝ} (ht : 0 ≤ top) (lo : ℝ) (he : 0 < ε) :
    ∃ d > 0, ∀ W U P b : ℝ, dist W w ≤ d → dist U u ≤ d → dist P p ≤ d →
      lo ≤ b → b ≤ top + d →
      ¬ Switch W U P d (a + d) b (c + d)
        (a + b + p * ((c - a + (top - b)) / (w - u)) + ε) := by
  by_contra! fail
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose W U P B hW hU hP hBlo hBtop sw using fun n => fail (d n) (by unfold d; positivity)
  obtain ⟨b, _, f, mono, hB⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, B n ∈ Set.Icc lo (top + 1) from fun n => ⟨hBlo n, (hBtop n).trans <|
      add_le_add le_rfl <|
         (div_le_one (show 0 < (n:ℝ)+1 by positivity)).mpr <| le_add_of_nonneg_left (Nat.cast_nonneg _)⟩)
  have hd : Tendsto (d ∘ f) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop
  have rise (r : ℝ) : Tendsto (fun i => r + d (f i)) atTop (𝓝 r) := by
    simpa only [add_zero, Function.comp_def] using hd.const_add r
  have hb := le_of_tendsto_of_tendsto hB (rise top)
    (Eventually.of_forall fun i => hBtop (f i))

  have near {g : ℕ → ℝ} {r : ℝ} (h : ∀ n, dist (g n) r ≤ d n) :
      Tendsto (g ∘ f) atTop (𝓝 r) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => h (f i)) hd)
  have lim := closed (hu.trans hw) hu hp (near hW) (near hU) (near hP)
    hd (rise a) hB (rise c)
    (((hB.const_add a).add ((((hB.const_sub top).const_add (c - a)).div_const (w - u)).const_mul p)).add_const ε)
    (Eventually.of_forall fun i => sw (f i))
  exact (lt_add_of_pos_right _ he).not_ge (lim.bound hu hp hw ha ht hb)

end Switch
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
