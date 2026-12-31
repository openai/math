module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Koszul copies bound

P8, A4c. Given a stamped family and a putative extension at `t`
whose rank is exactly the tangent, its cost is bounded by the cost
tangent (at differentiability points). We stay in emitter order throughout.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics

open OrderDual ArithmeticIntersections Filter Topology

variable {K : Sky} {R : Arith} {k : Seat R K} {C : R.Bundle} [R.Coherent]

/-- The discrete construction. The assumptions have `X=stamp(s)`,
`Y=stamp(t)`, `j(v)` the envelope based at `t`, `t-s` the step.
The rightmost containment in the induction invariant makes it
possible to use the two-copy overlap at the next step. -/
theorem copies (M : Mechanics k C) {p q : Nat.Primes} (hpq : p ≠ q)
    {s t : ℝ} (hs : 0 < s) (ht : s < t)
    (X : k.Ecut C s) (Y : k.Ecut C t) (j : k.Ink C)
    (hrad : ∀ r, k.rad C r s t Y = X)
    {H G : ℝ} (hH : k.ht C s X = H) (hG : k.ht C t Y = G)
    (hj : j t = Y)
    (hr : ∀ r ⦃v w⦄, t ≤ v → v ≤ w → k.rad C r v w (j w) ≤ j v)
    (n : ℕ) {w : ℝ} (hw : w = t + n * (t - s)) :
    ∃ U : k.Ecut C w, j w ≤ U ∧ U ≤ up k C q s w X ∧
      rk U = rk Y + n * (rk Y - rk X) ∧
      k.ht C w U ≤ ↑(G + n * (G - H) : ℝ) := by
  have ht' := hs.trans ht
  have hy := (rad_le k C Y X).mp (hrad q).le
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hw ⊢
    subst w
    exact ⟨Y, hj.le, hy, rfl, hG.le⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hw ⊢
    let v := t + n * (t - s)
    have hv : t ≤ v := le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
    have hw' : t + v = s + w := by rw [hw]; unfold v; ring
    have hvw : v ≤ w := by linarith only [ht, hw']
    have hv' := ht'.trans_le hv
    have hw'' := hv'.trans_le hvw
    have htw := hv.trans hvw
    obtain ⟨Z, hjz, hqz, hrank, hcost⟩ := ih (w := v) rfl
    have h := M.overlap hpq hs ht (ht.le.trans hv) hw' X Y Z (hrad p) hqz
    refine ⟨up k C p v w Z ⊓ up k C q t w Y, le_inf ?_ ?_, inf_le_right.trans ?_, ?_, ?_⟩
    · exact (rad_le ..).mp ((hr p hv hvw).trans hjz)
    · exact (rad_le ..).mp ((hr q le_rfl htw).trans hj.le)
    · rw [← M.up_trans q hs ht.le htw]
      exact up_mono _ _ _ _ _ hy
    · have e := rk_sup_add_rk_inf (up k C p v w Z) (up k C q t w Y)
      rw [h, M.rk_up p hv' hvw, hrank, M.rk_up q ht' htw, M.rk_up q ht' htw, M.rk_up p hs ht.le] at e
      linarith only [e, hw']
    · have hsub := M.ht_sub hw'' (up k C p v w Z) (up k C q t w Y)
      rw [h, M.ht_up p hv' hvw, M.ht_up q ht' htw, M.ht_up q ht' htw, M.ht_up p hs ht.le,
        hH, hG] at hsub
      have a := hsub.trans (add_le_add hcost le_rfl)
      rw [← EReal.coe_add, show G + n * (G - H) + G = H + (G + (n + 1 : ℝ) * (G - H)) by ring,
        EReal.coe_add] at a
      exact EReal.addLECancellable_coe H a

theorem lsc (w : ℝ) : LowerSemicontinuous (k.ht C w) := by
  intro x a h
  filter_upwards [Arith.Coherent.usc (k.ET C w) x.ofDual (-a) (EReal.lt_neg_comm.mp h)]
    with y hy
  exact EReal.lt_neg_comm.mp hy

private theorem secant {f : ℝ → ℝ} {t d h : ℝ} (hf : HasDerivAt f d t) (hh : 0 < h) :
    Tendsto (fun n : ℕ => f t + n * (f t - f (t - h / n))) atTop (𝓝 (f t + h * d)) := by
  have hseq : Tendsto (fun n : ℕ => t - h / n) atTop (𝓝[≠] t) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using tendsto_const_nhds (x := t) |>.sub (tendsto_const_div_atTop_nhds_zero_nat h)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (sub_lt_self _ (by positivity)).ne
  apply tendsto_const_nhds.add
  refine (tendsto_const_nhds.mul (hf.tendsto_slope.comp hseq)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change h * slope f t (t - h / n) = _
  rw [slope_def_field, show t - h / n - t = -(h / n) by ring]
  field_simp
  ring

/-- Koszul cost bound from differentiability of rank and cost.
All hypotheses are at fixed threshold; only behavior of the stamp at
and below the threshold width is required. -/
theorem tangent (M : Mechanics k C) {t : ℝ} (ht : 0 < t)
    (stamp j : k.Ink C)
    (hrad : ∀ r ⦃s⦄, 0 < s → s < t → k.rad C r s t (stamp t) = stamp s)
    (hj : j t = stamp t)
    (hr : ∀ r ⦃v w⦄, t ≤ v → v ≤ w → k.rad C r v w (j w) ≤ j v)
    (H : ℝ → ℝ) (hH : ∀ s, 0 < s → s ≤ t → k.ht C s (stamp s) = H s)
    {d b : ℝ} (hd : HasDerivAt (fun s => rk (stamp s)) d t) (hb : HasDerivAt H b t)
    {w : ℝ} (hw : t ≤ w)
    (hrank : rk (j w) = rk (stamp t) + (w - t) * d) :
    k.ht C w (j w) ≤ ↑(H t + (w - t) * b : ℝ) := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [hj, hH _ ht le_rfl, sub_self, zero_mul, add_zero]
  replace hw := sub_pos.mpr hw
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Nat.Primes
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨δ, hδ, hlsc⟩ := Metric.eventually_nhds_iff.mp (lsc w (j w) a ha')
  have hevent : ∀ᶠ _ : ℕ in atTop, False := by
    have dseq := secant hd hw
    rw [← hrank] at dseq
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (w - t)).eventually (gt_mem_nhds ht),
      (EReal.tendsto_coe.mpr (secant hb hw)).eventually (gt_mem_nhds ha),
      dseq.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))]
      with n hn hn' ha hd
    let s := t - (w - t) / n
    have hs : 0 < s := sub_pos.mpr hn'
    have hs' : s < t := sub_lt_self _ (by positivity)
    have ew : w = t + n * (t - s) := by
      unfold s
      field_simp
      ring
    obtain ⟨U, hju, -, hrank, hcost⟩ := M.copies hpq hs hs' _ _ j (fun r => hrad r hs hs')
        (hH _ hs hs'.le) (hH _ ht le_rfl) hj hr n ew
    have hδU : dist U (j w) < δ := by
      rw [dist_comm, dist_eq_rdist, rdist_of_le hju, hrank, sub_lt_iff_lt_add']
      exact hd
    exact (hlsc hδU).not_ge (hcost.trans (le_of_lt ha))
  exact hevent.exists.choose_spec

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Mechanics
