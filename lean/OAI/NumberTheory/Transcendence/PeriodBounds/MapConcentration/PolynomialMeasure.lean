module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.StableGerms
public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Counting
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.PivotErrors
import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Probes
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.GridInterpolation

/-!
# Measuring arithmetic polynomials

Use critical-resolution noisy interpolation on arithmetic data.
Feed it with BoundedPolynomials packaging from OAI.NumberTheory.Transcendence.IteratedPeriods.N.Interpolation.Grid
(including adaptations).

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open ReturnBounds Budget OAI.NumberTheory.Transcendence.Arith.GridInterpolation
open Real (exp)

variable {ι : Type} [Fintype ι] {n d : ℕ}
  {E G : Type} [NormedField G]
  {B : Budget}

local notation "h" => Fintype.card ι

open BoundedPolynomials in
private theorem diff_cost (hd : (h + 1) * n ≤ d)
    (hr : (d : ℝ) ≤ B.rate) (a b : CoefficientTable ι n) :
    (polynomial a - polynomial b).totalDegree ≤ d ∧ B.OK 1 (polynomial a - polynomial b) := by
  classical
  constructor
  · exact (totalDegree_sub ..).trans
      ((max_le (totalDegree_polynomial_le a) (totalDegree_polynomial_le b)).trans
        ((Nat.mul_le_mul_right n (Nat.le_succ _)).trans hd))
  rw [OK, B.one, PolyAction.norm_eq_sum_on
    (monomialIndex (D := n)) monomialIndex.injective]
  · refine (Finset.sum_le_sum (fun i _ => (size_sub a b).coeff _)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hn : (n : ℝ) ≤ exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hn _) (by positivity))
    rw [← pow_succ, ← Real.exp_nat_mul, Real.exp_le_exp]
    apply le_trans _ hr
    exact_mod_cast hd
  · intro m hm
    by_contra bad
    exact (mem_support_iff.mp hm)
      (by
        rw [coeff_sub]
        change coeff m (polynomial a) - coeff m (polynomial b) = 0
        rw [coeff_polynomial_eq_zero a m bad, coeff_polynomial_eq_zero b m bad, sub_self])

private theorem distinguish [NormedField E] [Algebra E G]
    (iso : ∀ c : E, ‖algebraMap E G c‖ = ‖c‖)
    {a : ι → E} {r : E} {ξ K : ℝ}
    (ball : BallBound (algebraMap E G ∘ a) ξ K)
    (sd : 1 ≤ d) {R : ℝ} (sR : 1 ≤ R) (hr : exp (-(2 * K)) ≤ ‖r‖ * R)
    (hR : R ^ d ≤ B 1)
    (high : B.rate ≤ d * K ^ ξ) {L : ℕ}
    (last : B (4 - L) ≤ exp (-(d * K ^ (1 - ξ))))
    {p : MvPolynomial ι ℤ} (hp : p.totalDegree ≤ d) (cost : B.OK 1 p)
    (tiny : B.OK (3 - L) (zoom a r p)) : p = 0 := by
  by_contra ne
  obtain ⟨z, hz, large⟩ := ball d sd p ne hp (by
    intro m
    exact (norm_coeff_le ..).trans (cost.le.trans
      (B.one.trans_le (Real.exp_le_exp.mpr high))))
  let x i := (z i - algebraMap E G (a i)) / algebraMap E G r
  have nr : 0 < ‖algebraMap E G r‖ := by
    rw [iso]
    exact pos_of_mul_pos_left ((Real.exp_pos _).trans_le hr) (by positivity)
  have e : point a r x = z := by
    funext i
    simp only [point, x]
    rw [mul_div_cancel₀ _ (norm_pos_iff.mp nr), add_sub_cancel]
  have hx (i) : ‖x i‖ ≤ R := by
    unfold x
    rw [norm_div, div_le_iff₀' nr, iso, ← dist_eq_norm]
    exact (dist_le_pi_dist z (algebraMap E G ∘ a) i).trans
      ((Metric.mem_ball.mp hz).le.trans hr)
  apply large.not_ge
  rw [← e, ← aeval_zoom]
  apply le_trans _ last
  rw [show (4 - L : ℤ) = (3 - L) + 1 by omega, B.add]
  exact (norm_eval₂Hom_le_pow (fun c => (iso c).le) sR hx _).trans (mul_le_mul tiny.le
    ((pow_le_pow_right₀ sR ((deg_zoom ..).trans hp)).trans hR) (by positivity) (B.pos _).le)

open BoundedPolynomials in
/-- GridCoordinate production. R controls the center and zoom-scale cost,
also pays for probe interpolation if taken ≥ M. -/
public theorem measure [NontriviallyNormedField E] [Algebra E G]
    (iso : ∀ c : E, ‖algebraMap E G c‖ = ‖c‖)
    (a : ι → E) :
    ∃ M : ℝ, 1 ≤ M ∧
    ∀ {ξ K : ℝ} {B : Budget} {D d n L : ℕ} {R : ℝ} {r : E},
      BallBound (algebraMap E G ∘ a) ξ K →
      Stable B a r d → B.Palette E D →
      (h + 1) * n ≤ d →
      M ≤ R → (∀ i, ‖a i‖ + 1 ≤ R) → exp (-(2 * K)) ≤ ‖r‖ * R → R ^ d ≤ B 1 →
      (d : ℝ) ≤ B.rate → B.rate ≤ d * K ^ ξ →
      0 < L → B (4 - L) ≤ exp (-(d * K ^ (1 - ξ))) →
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I),
        (n : ℝ) ^ (h + 1) ≤ L * (Fintype.card I * (D * B.rate)) ∧
        Fleet B a r d I := by
  classical
  obtain ⟨M, hm, probe⟩ := probes ι E
  refine ⟨M, hm, ?_⟩
  intro ξ K B D d n L R r ball s pal hd hmr ha hr hR low high hL last
  have sR := hm.trans hmr
  have hM := (pow_le_pow_left₀ (by positivity) hmr d).trans hR
  obtain ⟨J, iJ, u, hc, hu, see⟩ := probe d s.pos
  let f (x : CoefficientTable ι n) j := eval (u j) (zoom a r (polynomial x))
  let g (x y : CoefficientTable ι n) := polynomial x - polynomial y
  have delta x y j : f x j - f y j = eval (u j) (zoom a r (g x y)) := by
    simp [g, f]
  have h₀ x y j : B.OK 2 (f x j - f y j) := by
    obtain ⟨gd, cost⟩ := diff_cost hd low x y
    rw [delta]
    refine (norm_eval_le (fun i => (hu j i).trans (by norm_num)) _).trans ?_
    exact (norm_zoom_pow sR
      (fun i => (add_le_add le_rfl s.high).trans (ha i)) gd).trans
        ((mul_le_mul cost.le hR (by positivity) (B.pos _).le).trans_eq (B.add ..).symm)
  have h₁ x y (close : ∀ j, B.OK (2 - L) (f x j - f y j)) : x = y := by
    obtain ⟨gd, cost⟩ := diff_cost hd low x y
    apply polynomial_injective
    apply sub_eq_zero.mp
    refine distinguish iso ball s.pos sR hr hR high last gd cost ?_
    refine (see _ ((deg_zoom ..).trans gd) _ (B.pos _).le
      (fun j => (delta x y j) ▸ (close j).le)).trans ?_
    rw [show (3 - L : ℤ) = 1 + (2 - L) by omega, B.add]
    exact mul_le_mul_of_nonneg_right hM (B.pos _).le
  have : Nonempty (CoefficientTable ι n) := ⟨fun _ => ⟨0, by positivity⟩⟩
  obtain ⟨I, iI, dI, small, many, χ, -, x, y, row, c, tiny, cheap, e⟩ :=
    exists_interpolable_rows s.scalars pal (hc.trans hM) f hL h₀ h₁
  have gd i := diff_cost hd low (x i) y
  have normed i j :
      χ * (f (x i) j - f y j) = eval (u j) (C χ * zoom a r (g (x i) y)) := by
    rw [delta, map_mul, eval_C]
  simp_rw [normed] at tiny e
  refine ⟨I, iI, dI, ?_, small, (u ∘ row), (fun l => hu _), χ, (fun i => g (x i) y), c,
    (fun i => (gd i).1), (fun i => (gd i).2.mono (by decide)), ?_, cheap, e⟩
  · rw [val, Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Nat.card_eq_fintype_card] at many
    exact Real.exp_le_exp.mp (exp_le_card.trans many)
  · intro i
    exact (see _ ((deg_C_mul ..).trans ((deg_zoom ..).trans (gd i).1)) 1 zero_le_one
      (tiny i)).trans ((mul_one _).trans_le hM)

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
