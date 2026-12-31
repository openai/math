module

public import OAI.NumberTheory.Langlands.MerUnits.OrderAlgebra
public import OAI.NumberTheory.Langlands.HadamardAPI
public import OAI.NumberTheory.Langlands.VerticalLemmas
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Polynomial growth inside vertical strips
-/

@[expose] public section

noncomputable section

open Complex Filter Set Asymptotics
open scoped Real

namespace OAI.NumberTheory.Langlands.MerUnits

private lemma norm_le_two_im (a b : ℝ) :
    ∀ᶠ z in verticalEnd (Icc a b), 1 + ‖z‖ ≤ 2 * |z.im| := by
  filter_upwards [verticalEnd_mem _, verticalEnd_ge _ (1 + max (-a) b)] with z hz hi
  have : |z.re| ≤ max (-a) b := abs_le.mpr
    ⟨by linarith [le_max_left (-a) b, hz.1], hz.2.trans (le_max_right ..)⟩
  linarith [norm_le_abs_re_add_abs_im z]

private lemma pl {g : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hd : DifferentiableOn ℂ g (re ⁻¹' Icc a b)) {C : ℝ} (hC : 0 < C)
    (hg : ∀ z : ℂ, z.re ∈ Icc a b → ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖)^2))
    (ha : ∀ᶠ z in verticalEnd {a}, ‖g z‖ ≤ 1)
    (hb : ∀ᶠ z in verticalEnd {b}, ‖g z‖ ≤ 1) :
    ∃ M > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b → ‖g z‖ ≤ M := by
  obtain ⟨s, hs⟩ := eventually_verticalEnd.mp ha
  obtain ⟨t, ht⟩ := eventually_verticalEnd.mp hb
  let T := max (0 : ℝ) (max s t) + max |a| |b|
  let M := Real.exp (C * (1 + T)^2)
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have small (z : ℂ) (hz : z.re ∈ Icc a b) (hi : |z.im| ≤ max s t) : ‖g z‖ ≤ M := by
    have : ‖z‖ ≤ T := (norm_le_abs_re_add_abs_im z).trans (by
      rw [add_comm]
      exact add_le_add (hi.trans (le_max_right ..)) (abs_le_max_abs_abs hz.1 hz.2))
    apply (hg z hz).trans
    unfold M
    gcongr
  refine ⟨M, Real.exp_pos _, fun z hz ↦ PhragmenLindelof.vertical_strip
    ?_ ?_ ?_ ?_ hz.1 hz.2⟩
  · exact DifferentiableOn.diffContOnCl (hd.mono (closure_minimal
      (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)))
  · obtain ⟨c, hc, hc'⟩ := exists_between (div_pos Real.pi_pos (sub_pos.mpr hab))
    refine ⟨c, hc', C * (4/c)^2, ?_⟩
    rw [inf_comm]
    change g =O[verticalEnd (Ioo a b)] _
    apply IsBigO.mono _ (verticalEnd_mono Ioo_subset_Icc_self)
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [verticalEnd_mem _, norm_le_two_im a b] with w hw hi
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (hg w hw).trans
    rw [Real.exp_le_exp, mul_assoc]
    have hstep : 1 + ‖w‖ ≤ 4/c * Real.exp (c * |w.im|/2) := hi.trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [Real.add_one_le_exp (c * |w.im|/2)])
    rw [show Real.exp (c * |w.im|) = Real.exp (c * |w.im|/2)^2 by
      rw [sq, ← Real.exp_add, add_halves], ← mul_pow]
    gcongr
  · intro w hw
    rcases le_total s |w.im| with hi|hi
    · exact (hs w hw hi).trans hM
    · exact small w (hw.symm ▸ left_mem_Icc.mpr hab.le) (hi.trans (le_max_left ..))
  · intro w hw
    rcases le_total t |w.im| with hi|hi
    · exact (ht w hw hi).trans hM
    · exact small w (hw.symm ▸ right_mem_Icc.mpr hab.le) (hi.trans (le_max_right ..))

/-- Vertical polynomial bounds on boundary lines interpolate for entire functions of
order at most one. -/
lemma EntireOrderOne.interpolate {f : MerUnits} (hf : f.EntireOrderOne) {a b : ℝ} (hab : a < b)
    (ha : (f:Mer).IsVerticalPolyOn {a}) (hb : (f:Mer).IsVerticalPolyOn {b}) :
    (f:Mer).IsVerticalPolyOn (Icc a b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  let n := (max i j).toNat
  let p : ℂ := a - 1
  let g z := f z / (z - p)^n
  have hw {z : ℂ} (hz : z.re ∈ Icc a b) : 1 ≤ ‖z - p‖ := by
    refine le_trans ?_ (re_le_norm _)
    simp only [p, sub_re, ofReal_re, one_re]
    linarith [hz.1]
  have hn {z : ℂ} (hz : z.re ∈ Icc a b) : 1 ≤ ‖(z - p)^n‖ := by
    rw [norm_pow]
    exact one_le_pow₀ (hw hz)
  have hn' {z : ℂ} (hz : z.re ∈ Icc a b) : 0 < ‖(z - p)^n‖ := zero_lt_one.trans_le (hn hz)
  have hd : DifferentiableOn ℂ g (re ⁻¹' Icc a b) := by
    intro z hz
    exact ((((ord_nonneg_iff ..).mp (hf.ord_nonneg z)).differentiableAt).fun_div
      (by fun_prop) (norm_pos_iff.mp (hn' hz))).differentiableWithinAt
  obtain ⟨C, hC, hf'⟩ := hf.growth 2 (by norm_num)
  have hg z (hz : (z : ℂ).re ∈ Icc a b) : ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖)^2) := by
    rw [show ‖g z‖ = _ from norm_div .., ← Real.rpow_two]
    exact (div_le_self (norm_nonneg _) (hn hz)).trans (hf' z)
  have aux {c : ℝ} (h : (f:Mer).VerticalBound {c} n) :
      ∀ᶠ z in verticalEnd {c}, ‖g z‖ ≤ 1 := by
    filter_upwards [h, verticalEnd_ge _ 1] with z hz hi
    rw [show ‖g z‖ = _ from norm_div .., norm_pow]
    have : |z.im| ≤ ‖z - p‖ := by simpa [p] using abs_im_le_norm (z - p)
    refine div_le_one_of_le₀ (hz.2.trans ?_) (by positivity)
    rw [zpow_natCast]
    gcongr
  obtain ⟨M, hM, h⟩ := pl hab hd hC hg
    (aux (hi.of_le (by dsimp [n]; omega))) (aux (hj.of_le (by dsimp [n]; omega)))
  refine ⟨_, .of_const_mul (C := M * 3^n) (k := n) ?_⟩
  filter_upwards [verticalEnd_mem _, norm_le_two_im a b, verticalEnd_ge _ ‖p‖] with z hz hi hp
  have : ‖z - p‖ ≤ 3 * |z.im| := (norm_sub_le ..).trans (by linarith)
  have hz' := h z hz
  rw [show ‖g z‖ = _ from norm_div .., div_le_iff₀ (hn' hz), norm_pow] at hz'
  rw [mul_assoc, zpow_natCast, ← mul_pow]
  exact hz'.trans (by gcongr)

lemma poly_X : (X:Mer).IsVerticalPoly := by
  intro a b
  exact ⟨_, .of_const_mul (k := 1) (C := 2) ((norm_le_two_im a b).mono fun z h ↦ by
    rw [val_apply, X_apply, zpow_one]; linarith)⟩

lemma poly_inv_X : (val X⁻¹).IsVerticalPoly := by
  intro a b
  apply Mer.IsVerticalPolyOn.of_bounded (C := 1)
  filter_upwards [verticalEnd_ge _ 1] with z hz
  rw [val_apply, inv_apply, X_apply, norm_inv]
  exact inv_le_one_of_one_le₀ (hz.trans (abs_im_le_norm z))

@[no_expose] private def Nice (f : MerUnits) : Prop :=
  f.EntireOrderOne ∧ (val f).IsVerticalPoly ∧ (val f⁻¹).IsVerticalPoly

private lemma Nice.one : Nice 1 := by
  have h : (val 1).IsVerticalPoly := by simpa using Mer.isVerticalPoly_const 1
  exact ⟨entireOrderOne_one, h, by simpa⟩

private lemma Nice.mul {f g} (hf : Nice f) (hg : Nice g) : Nice (f * g) := by
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · rw [map_mul]; exact hf.2.1.mul hg.2.1
  · rw [mul_inv, map_mul]; exact hf.2.2.mul hg.2.2

private lemma Nice.pow {f} (hf : Nice f) (n : ℕ) : Nice (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private lemma nice_linear (w : ℂ) : Nice (X.translate w) := by
  refine ⟨entireOrderOne_X.translate w, poly_X.translate w, ?_⟩
  rw [← map_inv]
  exact poly_inv_X.translate w

private lemma clear (f : MerUnits) (h : {s | f.ord s < 0}.Finite) :
    ∃ q, Nice q ∧ ∀ z, 0 ≤ (q*f).ord z := by
  suffices ∀ S : Finset ℂ, ∃ q, Nice q ∧ ∀ z ∈ S, 0 ≤ (q*f).ord z by
    obtain ⟨q, hq, h'⟩ := this h.toFinset
    refine ⟨q, hq, fun z ↦ ?_⟩
    by_cases hz : f.ord z < 0
    · exact h' z (h.mem_toFinset.mpr hz)
    rw [ord_mul]
    exact add_nonneg (hq.1.ord_nonneg z) (le_of_not_gt hz)
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, .one, by simp⟩
  | @insert w S _ ih =>
    obtain ⟨q, hq, h'⟩ := ih
    have hn := (nice_linear (-w)).pow (-(q*f).ord w).toNat
    refine ⟨_, hn.mul hq, fun z hz ↦ ?_⟩
    rw [mul_assoc, ord_mul]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [ord_pow, ord_translate, add_neg_cancel, ord_X, ite_eq_left rfl, mul_one]
      omega
    exact add_nonneg (hn.1.ord_nonneg _) (h' z hz)

lemma QuotOrderOne.interpolate [Hadamard] {f : MerUnits} (hf : f.QuotOrderOne)
    (h : {s | f.ord s < 0}.Finite) {a b : ℝ} (hab : a < b)
    (ha : (f:Mer).IsVerticalPolyOn {a}) (hb : (f:Mer).IsVerticalPolyOn {b}) :
    (f:Mer).IsVerticalPolyOn (Icc a b) := by
  obtain ⟨q, hq, h'⟩ := clear f h
  have he := (hq.1.quotOrderOne.mul hf).entireOrderOne h'
  rw [← inv_mul_cancel_left q f, map_mul]
  refine (hq.2.2 a b).mul (he.interpolate hab ?_ ?_)
  · rw [map_mul]; exact (by simpa using hq.2.1 a a : (val q).IsVerticalPolyOn {a}).mul ha
  · rw [map_mul]; exact (by simpa using hq.2.1 b b : (val q).IsVerticalPolyOn {b}).mul hb

end OAI.NumberTheory.Langlands.MerUnits
