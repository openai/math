module

public import OAI.NumberTheory.Transcendence.Entropic.P.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Entropy of square-grid quantization

Moment bounds control the entropy of a quantized complex random variable.
They also bound the entropy cost of refining a statistic when possible
values are separated on each fiber.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Real

variable {Ω : Type*}

theorem H_int (μ : Law Ω) (f : Ω → ℤ) {t : ℝ} (ht : 0 < t) :
    μ.H f ≤ log (1 + 2 / (exp t - 1)) + t * μ.avg (fun x => |(f x : ℝ)|) := by
  let q (i : ℤ) := exp (-t * |(i : ℝ)|)
  let c := 1 + 2 / (exp t - 1)
  have ht' : 1 < exp t := one_lt_exp_iff.mpr ht
  have hden : 0 < exp t - 1 := sub_pos.mpr ht'
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq : HasSum q c := by
    have h := hasSum_geometric_of_lt_one (exp_pos _).le hm
    convert h.int_rec (h.mul_right (exp (-t))) using 1
    · ext (n | n)
      · simp [q, mul_comm (-t), ← exp_nat_mul]
      · change q (-(n.succ : ℤ)) = exp (-t) ^ n * exp (-t)
        rw [← pow_succ]
        unfold q
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity),
          mul_comm, exp_nat_mul]
    · dsimp [c]
      rw [exp_neg]
      field_simp
      ring
  have b := (μ.map f).gibbs (fun i => q i / c) (fun i _ => div_pos (exp_pos _) hc) (by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hc]
    exact (hq.summable.sum_le_tsum _ fun i _ => (exp_pos _).le).trans_eq hq.tsum_eq)
  rw [Law.avg_map] at b
  refine b.trans_eq ?_
  calc
    _ = μ.avg (fun x => log c + t * |(f x : ℝ)|) := by
      apply Law.avg_congr
      intro x _
      unfold q
      rw [log_div (exp_pos _).ne' hc.ne', log_exp]
      ring
    _ = _ := by rw [Law.avg_add, Law.avg_const, Law.avg_const_mul]

theorem H_int_scale (μ : Law Ω) (f : Ω → ℤ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H f ≤ log R + 2 + μ.avg (fun x => |(f x : ℝ)|) / R := by
  have hr : 0 < R := by positivity
  refine (H_int μ f (inv_pos.mpr hr)).trans ?_
  rw [← div_eq_inv_mul]
  gcongr
  have h : R⁻¹ ≤ exp R⁻¹ - 1 := by linarith [add_one_le_exp R⁻¹]
  calc
    _ ≤ log (R * 3) := by
      have : 0 < exp R⁻¹ - 1 := (inv_pos.mpr hr).trans_le h
      apply log_le_log (by positivity)
      have : 2 / (exp R⁻¹ - 1) ≤ 2 * R := by
        rw [← div_inv_eq_mul]
        gcongr
      linarith
    _ ≤ _ := by
      rw [log_mul hr.ne' (by norm_num : (3:ℝ) ≠ 0)]
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

theorem H_floor (μ : Law Ω) (f : Ω → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (fun x => ⌊f x⌋) ≤ log R + 4 + (R^2)⁻¹ * μ.avg (fun x => f x ^ 2) := by
  refine (H_int_scale μ _ hR).trans ?_
  have h : μ.avg (fun x => R⁻¹ * |(⌊f x⌋ : ℝ)|) ≤
      μ.avg (fun x => 2 + (R^2)⁻¹ * f x ^ 2) := by
    have : 0 < R := by positivity
    apply μ.avg_mono
    intro x _
    rw [inv_mul_le_iff₀ this]
    rw [abs_le]
    constructor
    · apply le_trans _ (show f x - 1 ≤ (⌊f x⌋ : ℝ) from by
        linarith [Int.lt_floor_add_one (f x)])
      field_simp
      nlinarith [sq_nonneg (f x + R / 2)]
    · apply (Int.floor_le (f x)).trans
      field_simp
      nlinarith [sq_nonneg (f x - R / 2)]
  rw [Law.avg_add, Law.avg_const, Law.avg_const_mul, Law.avg_const_mul,
    ← div_eq_inv_mul] at h
  linarith

/-- Square grid with cell diameter at most `r`. -/
def cell (r : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊2 / r * z.re⌋, ⌊2 / r * z.im⌋)

theorem cell_diam {r : ℝ} (hr : 0 < r) {z w : ℂ}
    (h : cell r z = cell r w) : dist z w < r := by
  have aux (x y : ℝ) (hxy : ⌊2 / r * x⌋ = ⌊2 / r * y⌋) :
      x - y < r / 2 := by
    have := Int.lt_floor_add_one (2 / r * x)
    rw [hxy] at this
    have : 2 / r * x < 2 / r * y + 1 :=
      this.trans_le (by gcongr; exact Int.floor_le _)
    field_simp at this
    linarith
  simp only [cell, Prod.mk.injEq] at h
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re, Complex.sub_im]
  nth_rw 1 [show r = r / 2 + r / 2 by ring]
  exact add_lt_add (abs_sub_lt_iff.mpr ⟨aux _ _ h.1, aux _ _ h.1.symm⟩)
    (abs_sub_lt_iff.mpr ⟨aux _ _ h.2, aux _ _ h.2.symm⟩)

theorem H_cell (μ : Law Ω) (f : Ω → ℂ) (r : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (fun x => cell r (f x)) ≤
      2 * log R + 8 + 4 / (R^2 * r^2) * μ.avg (fun x => ‖f x‖ ^ 2) := by
  refine (μ.H_pair_le (fun x => ⌊2 / r * (f x).re⌋)
    (fun x => ⌊2 / r * (f x).im⌋)).trans ?_
  refine (add_le_add (H_floor μ _ hR) (H_floor μ _ hR)).trans ?_
  have hsum :
      μ.avg (fun x => (2 / r * (f x).re)^2) + μ.avg (fun x => (2 / r * (f x).im)^2) =
      4 / r ^ 2 * μ.avg (fun x => ‖f x‖ ^ 2) := by
    rw [← Law.avg_add, ← Law.avg_const_mul]
    apply Law.avg_congr
    intro x _
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  apply le_of_eq
  linear_combination (R^2)⁻¹ * hsum

/-- Separated possible values conditional on a statistic. -/
def FiberSeparated {S : Type*} (s : Ω → S) (d : Ω → ℂ) (r : ℝ) : Prop :=
  ∀ x y, s x = s y → d x ≠ d y → r ≤ dist (d x) (d y)

theorem H_fiberSeparated {S : Type*} (μ : Law Ω) {s : Ω → S} {d : Ω → ℂ} {r : ℝ}
    (hr : 0 < r) (hd : FiberSeparated s d r) {R : ℝ} (hR : 1 ≤ R) :
    μ.H (s ⊔ᵣ d) ≤ μ.H s +
      (2 * log R + 8 + 4 / (R^2 * r^2) * μ.avg (fun x => ‖d x‖ ^ 2)) := by
  refine le_trans ?_ (add_le_add le_rfl (H_cell μ d r hR))
  refine le_trans (Law.H_mono ?_) (μ.H_pair_le _ _)
  intro x _ y _ h
  simp only [Law.pair_apply, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, of_not_not (fun hn =>
    (cell_diam hr h.2).not_ge (hd _ _ h.1 hn))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
