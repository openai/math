module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Lanes
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks.Profile
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks.Interpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Analysis
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Hinge
import OAI.Analysis.Langlands.AngularFourierInversion
import OAI.Analysis.Langlands.LaplaceDecay

/-!
# Extracting independent translates

Assemble `peaks` for P7.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real Frequency

namespace Peaks

open Analysis.Langlands

/-!
## Uniform frequency cost for the family

Λ-weighted L¹ norm of the Fourier transform, bounded via Plancherel
on the function and its first derivative only.
-/

open MeasureTheory
open scoped ContDiff

variable {Φ : Set (ℝ → ℂ)}

private def tail (t : ℝ) : ℝ := 18 * (1 + |t|) ^ (-(3 / 2) : ℝ)

private lemma int_tail : Integrable tail := by
  exact (integrable_one_add_norm (r := 3 / 2) (E := ℝ) (by norm_num)).const_mul _

private lemma young {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    a * logCost t ≤ a ^ 2 + (|t| * a) ^ 2 + tail t := by
  let x := 1 + |t|
  have hx : 1 ≤ x := le_add_of_nonneg_right (abs_nonneg t)
  have h : logCost t ≤ 6 * x ^ (1 / 4 : ℝ) := by
    have h₀ : log (2 + |t|) ≤ log 2 + log x := by
      rw [← log_mul (by norm_num) (by positivity)]
      exact log_le_log (by positivity) (by unfold x; linarith [abs_nonneg t])
    unfold logCost
    linarith [log_le_rpow_div (show 0 ≤ x by positivity) (show (0 : ℝ) < 1 / 4 by norm_num),
      one_le_rpow hx (show (0 : ℝ) ≤ 1 / 4 by norm_num), log_le_sub_one_of_pos
        (show (0 : ℝ) < 2 by norm_num)]
  let y := x ^ (-3 / 4 : ℝ)
  have hy : x ^ (1 / 4 : ℝ) = y * (1 + |t|) := by
    rw [show (1 / 4 : ℝ) = -3 / 4 + 1 by norm_num, rpow_add_one (by positivity)]
  have ht : tail t = 18 * y ^ 2 := by
    unfold y tail
    rw [← rpow_mul_natCast (by positivity)]
    norm_num [x]
  rw [hy] at h
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left h ha, sq_nonneg (a - 3 * y),
    sq_nonneg (|t| * a - 3 * y)]

open scoped FourierTransform in
private lemma plancherel {φ : ℝ → ℂ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => ‖angFT φ t‖ ^ 2) ∧
      (∫ t, ‖angFT φ t‖ ^ 2) = (2 * π) * ∫ x, ‖φ x‖ ^ 2 := by
  let g := hc.toSchwartzMap hd
  have e (t : ℝ) : angFT φ t = (𝓕 g) ((-(2 * π))⁻¹ * t) := by
    rw [angFT_eq_fourier]
    rfl
  simp_rw [e]
  constructor
  · exact (((𝓕 g).memLp _).integrable_norm_pow (p := 2) (by decide)).comp_mul_left'
      (inv_ne_zero (neg_ne_zero.mpr (show 2 * π ≠ 0 by positivity)))
  · have h := Measure.integral_comp_mul_left (fun ξ => ‖(𝓕 g) ξ‖ ^ 2) ((-(2 * π))⁻¹)
    rw [h, g.integral_norm_sq_fourier,
      inv_inv, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
    rfl

private def bill (φ : ℝ → ℂ) : ℝ :=
  ∫ t, ‖angFT φ t‖ * logCost t

private lemma bill_est {φ : ℝ → ℂ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    bill φ ≤ (2 * π) * (∫ x, ‖φ x‖ ^ 2) + (2 * π) * (∫ x, ‖deriv φ x‖ ^ 2) +
      ∫ t, tail t := by
  obtain ⟨i, e⟩ := plancherel hd hc
  obtain ⟨i', e'⟩ := plancherel (contDiff_infty_iff_deriv.mp hd).2 hc.deriv
  rw [← e, ← e', ← integral_add' i i', ← integral_add (i.add i') int_tail]
  refine integral_mono_of_nonneg (.of_forall fun t =>
    mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_logCost _)))
    ((i.add i').add int_tail) (.of_forall fun t => ?_)
  have eqn : ‖angFT (deriv φ) t‖ = |t| * ‖angFT φ t‖ := by
    rw [angFT_deriv (hd.differentiable (by simp))
      (hd.continuous.integrable_of_hasCompactSupport hc)
      ((contDiff_infty_iff_deriv.mp hd).2.continuous.integrable_of_hasCompactSupport hc.deriv)]
    simp
  simp only [Pi.add_apply, eqn]
  exact young (norm_nonneg (angFT φ t)) t

private lemma l2_bound {φ : ℝ → ℂ} {R K : ℝ} (hs : Function.support φ ⊆ Set.Icc (-R) R)
    (hb : ∀ x, ‖φ x‖ ≤ K) :
    (∫ x, ‖φ x‖ ^ 2) ≤ K ^ 2 * volume.real (Set.Icc (-R) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-R) R)]
  · refine (le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      isCompact_Icc.measure_lt_top (fun x _ => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact hb x
  · intro x hx
    have : φ x = 0 := by_contra fun h => hx (hs h)
    simp [this]

private lemma uniform_bill (hf : Family Φ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ φ ∈ Φ, bill φ ≤ K := by
  obtain ⟨R, -, hs⟩ := hf.support
  obtain ⟨K, -, hK⟩ := hf.bound 0 (by decide)
  obtain ⟨K', -, hK'⟩ := hf.bound 1 le_rfl
  simp only [iteratedDeriv_zero] at hK
  simp only [iteratedDeriv_one] at hK'
  let b := fun k : ℝ => (2 * π) * (k ^ 2 * volume.real (Set.Icc (-R) R))
  refine ⟨max 0 (b K + b K' + ∫ t, tail t), le_max_left .., fun φ hφ => le_max_of_le_right ?_⟩
  have hc : HasCompactSupport φ :=
    .of_support_subset_isCompact isCompact_Icc (hs _ hφ)
  have hs' : Function.support (deriv φ) ⊆ Set.Icc (-R) R :=
    (subset_tsupport _).trans <|
      tsupport_deriv_subset.trans (closure_minimal (hs _ hφ) isClosed_Icc)
  refine (bill_est (hf.smooth φ hφ) hc).trans ?_
  unfold b
  gcongr
  · exact l2_bound (hs _ hφ) (hK _ hφ)
  · exact l2_bound hs' (hK' _ hφ)

/-!
## Filtered signals meet the hypotheses

Bridge the peak interface hypotheses (premise, failure, etc.)
to the abstract problem for filtered signals.
-/

private def cost (t : ℝ) := log (logCost t)

private lemma cost_nonneg (t) : 0 ≤ cost t :=
  log_nonneg (one_le_logCost _)

private lemma exp_cost (t) : exp (cost t) = logCost t :=
  exp_log (zero_lt_one.trans_le (one_le_logCost _))

variable {a : FinPlace ℚ → ℂ} {β R : ℝ}
variable (g : Profile a β R)

private def family (t : ℝ) (r : ℕ) (x : ℝ) : ℂ :=
  pulse a (g.ψ r) t x

/-- Failure transfers through filtering: a bound for the profile
controls all tests by their Fourier bill. -/
private lemma fail (hf : Family Φ) (hs : ∀ φ ∈ Φ, Supported φ R)
    (hne : ¬ Error Φ β (signal a)) (p A : ℝ) :
    ∃ t x, 0 ≤ x ∧ exp (A + cost t + β * x + p * L x) < ‖family g t 0 x‖ := by
  by_contra! h
  obtain ⟨K, hk, hb⟩ := uniform_bill hf
  apply hne
  refine ⟨K * exp A, ⌈p⌉₊, by positivity, fun φ hφ t x hx => ?_⟩
  let M := exp A * (1 + x) ^ ⌈p⌉₊ * exp (β * x)
  have hm : 0 ≤ M := by unfold M; positivity
  have bound (u : ℝ) : ‖signal a (g.ψ 0) u x‖ ≤ M * logCost u := by
    rw [← norm_pulse, ← exp_cost]
    unfold M
    rw [← exp_L hx, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
    refine (h u x hx).trans (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil p) (L_nonneg hx)]
  have coin : g.ψ 0 * φ = φ := by
    ext1 y
    by_cases hz : φ y = 0
    · simp [hz]
    rw [Pi.mul_apply, g.plateau _ y (hs φ hφ y hz), one_mul]
  rw [← coin]
  calc
    _ ≤ bill φ * M * logCost t := by
      have hcompact := (hs φ hφ).compact
      exact transfer (g.support _).compact (hf.smooth φ hφ).continuous
        hcompact (integrable_angFT_cost hcompact (hf.smooth φ hφ)) x hm bound t
    _ ≤ K * M * logCost t := by
      have := one_le_logCost t
      gcongr
      exact hb _ hφ
    _ = _ := by unfold M logCost; ring

variable {α C₀ : ℝ}

-- Crude bound with no frequency factor or smoothness hypothesis,
-- allowing bounded shifts.
private lemma weight_bound (p : FinPlace ℚ) (ha : ‖a p‖ ≤ C₀ * (p.q : ℝ) ^ α)
    {x S : ℝ} (hx : 0 ≤ x) (hp : |log p.q - x| ≤ S) (t : ℝ) :
    ‖weight a t p‖ ≤ exp (C₀ + S + |α - 1| * S + (α - 1) * x + L x) := by
  have hq : 1 < (p.q : ℝ) := (PNT.ideals ℚ).one_lt p
  have hS := (abs_nonneg _).trans hp
  have log_bound : log p.q ≤ exp (S + L x) := calc
    _ ≤ x + S := by linarith [(abs_le.mp hp).2]
    _ ≤ (S + 1) * (1 + x) := by nlinarith
    _ ≤ _ := by
      rw [exp_add, exp_L hx]
      gcongr
      exact add_one_le_exp _
  have aq : ‖a p‖ ≤ exp (C₀ + log p.q * α) := by
    refine ha.trans ?_
    rw [rpow_def_of_pos (by positivity), exp_add]
    gcongr
    linarith only [add_one_le_exp C₀]
  rw [weight, norm_mul, osc_norm, mul_one, norm_mul, Complex.norm_real, norm_of_nonneg
    (div_nonneg (log_pos hq).le (by positivity))]
  calc
    _ ≤ exp (S + L x - log p.q) * exp (C₀ + log p.q * α) :=
      mul_le_mul (by rw [exp_sub, exp_log (by positivity)]; gcongr) aq (norm_nonneg _)
        (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hp (abs_nonneg (α - 1))
      rw [← abs_mul] at h
      linarith only [(abs_le.mp h).2]

private lemma crude (ha : ∀ p, ‖a p‖ ≤ C₀ * (p.q : ℝ) ^ α) (k : ℕ) :
    ∃ B : ℝ, ∀ t r (x y : ℝ), 0 ≤ x → |y - x| ≤ k →
      ‖family g t r y‖ ≤ exp (B + α * x + L x) := by
  let S := g.radius + k
  refine ⟨C₀ + 2 * S + |α - 1| * S + g.K, fun t r x y hx hy => ?_⟩
  rw [family, pulse_sum t (g.support r) (b := x + S) (by unfold S; linarith [(abs_le.mp hy).2])]
  have card : ((primes (x + S)).card : ℝ) ≤ exp (x + S) := by
    exact card_through _ (by positivity)
  refine (sum_bound card (u := C₀ + S + |α - 1| * S + (α - 1) * x + L x + g.K)
    (fun p _ => ?_)).trans (by apply le_of_eq; congr 1; ring)
  by_cases hz : g.ψ r (log p.q - y) = 0
  · rw [hz, mul_zero, norm_zero]
    exact (exp_pos _).le
  have hp : |log p.q - x| ≤ S :=
    (abs_sub_le _ y _).trans (add_le_add (g.support r _ hz) hy)
  exact mul_bound (weight_bound p (ha p) hx hp t)
    ((g.bound ..).trans (by linarith only [add_one_le_exp g.K]))

private lemma has_problem (hf : Family Φ) (hp : Premise Φ α a)
    (ha : ∀ p, ‖a p‖ ≤ C₀ * (p.q : ℝ) ^ α)
    (hne : ¬ Error Φ (α - 1 / 2) (signal a)) :
    ∃ (R : ℝ) (g : Profile a (α - 1 / 2) R), Problem (α - 1 / 2) cost (family g) := by
  obtain ⟨R, hR, hs⟩ := hf.support
  have sup (φ) (hφ : φ ∈ Φ) : Supported φ R :=
    fun _ hx => abs_le.mpr (hs _ hφ hx)
  obtain ⟨φ, hφ, u, hu⟩ : ∃ φ ∈ Φ, ∃ u, angFT φ u ≠ 0 := by
    by_contra! h
    apply hne
    refine ⟨0, 0, le_rfl, fun φ hφ t x _ => ?_⟩
    have e : φ = 0 := by
      have hc := (hf.smooth φ hφ).continuous
      have hi : Integrable φ := hc.integrable_of_hasCompactSupport (sup φ hφ).compact
      funext y
      exact eq_of_angFT_eq hi (integrable_zero ..)
        (funext fun s => (h φ hφ s).trans (angFT_zero_left _).symm)
        hc.continuousAt continuousAt_const
    simp [e, signal]
  have hc := (hf.smooth φ hφ).continuous
  obtain ⟨g⟩ := profile hR (sup _ hφ) hc (soft (sup _ hφ) hc (hp φ hφ)) u hu
  exact ⟨R, g, {
    cost := cost_nonneg
    continuous := fun t r => pulse_cont t (g.support r) (g.lip r).continuous
    weak := g.weak
    crude := by simpa using crude g ha
    fail := fail g hf sup hne
    regular := g.regular
  }⟩

/-!
## Mesh-stable lanes by recombination

Insert the frequency and apply the interpolation coefficients to shifted
profiles (compare P7, equation `eq:select` and start of
the prime graph section).
-/

variable {k : ℕ} {C : ℝ} (w : Interpolation β cost (family g) k C)

private def paint (j : Fin k) (y : ℝ) : ℂ :=
  ∑ h : Fin k, osc (w.t * y) * g.ψ w.r (y - (w.T + h.val)) * w.c h j

private lemma atom_move (t y z d : ℝ) (r : ℕ) :
    ‖osc (t * y) * g.ψ r (y - d) - osc (t * z) * g.ψ r (z - d)‖ ≤
      (1 + |t|) * g.K * |y - z| := by
  rw [show t * y = t * z + t * (y - z) by ring, osc_add, mul_assoc, ← mul_sub, norm_mul,
    osc_norm, one_mul]
  -- insert ψ(y−d)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g.ψ r (y - d)) _).trans ?_
  rw [← sub_one_mul, norm_mul]
  calc
    _ ≤ |t * (y - z)| * g.K + g.K * dist (y - d) (z - d) :=
      add_le_add
        (mul_le_mul Real.norm_exp_I_mul_ofReal_sub_one_le (g.bound ..) (norm_nonneg _)
          (abs_nonneg _))
        (by rw [← dist_eq_norm]; exact (g.lip r).dist_le_mul ..)
    _ = _ := by rw [dist_sub_right, Real.dist_eq, abs_mul]; ring

private lemma paint_support (j : Fin k) (y) (hy : g.radius + k < |y - w.T|) :
    paint g w j y = 0 := by
  apply Finset.sum_eq_zero
  intro h _
  have e : g.ψ w.r (y - (w.T + h.val)) = 0 := by
    by_contra hn
    apply hy.not_ge
    apply (abs_sub_le y (w.T + h.val) w.T).trans
    refine add_le_add (g.support _ _ hn) ?_
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact_mod_cast h.isLt.le
  rw [e, mul_zero, zero_mul]

private lemma response (j : Fin k) (u : ℝ) :
    (∑' p : FinPlace ℚ, (log p.q / p.q : ℝ) * a p *
        paint g w j (log p.q + u)) =
      osc (w.t * u) * ∑ h, family g w.t w.r (w.T + h.val - u) * w.c h j := by
  let b := w.T + k - u + g.radius
  rw [tsum_eq_sum (s := primes b)]
  · simp only [paint, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    have hb : w.T + h.val - u + g.radius ≤ b := by unfold b; gcongr; exact h.isLt.le
    rw [family, pulse_sum _ (g.support _) hb, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [weight, mul_add, osc_add,
      show log p.q + u - (w.T + h.val) = log p.q - (w.T + h.val - u) by ring]
    ring
  · intro p hp
    rw [mem_primes, not_le] at hp
    unfold b at hp
    rw [paint_support, mul_zero]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

private lemma paint_bound (hK : g.K ≤ exp w.q) (hk : (k : ℝ) ≤ exp w.q) (hq : 0 ≤ w.q)
    (j : Fin k) (y) :
    ‖paint g w j y‖ ≤ exp (-β * w.T - cost w.t - 100 * w.q) := by
  refine (sum_fin_bound hk (u := w.q + (-β * w.T - cost w.t - 110 * w.q)) ?_).trans
    (exp_le_exp.mpr (by linarith))
  intro h
  refine mul_bound ?_ (w.coeff ..)
  rw [norm_mul, osc_norm, one_mul]
  exact (g.bound ..).trans hK

private lemma paint_mesh (hK : g.K ≤ exp w.q) (hk : (k : ℝ) ≤ exp w.q) (hq : 0 ≤ w.q)
    (hT : 2 * |β| ≤ w.T) (j : Fin k) (y z) (h : |y - z| ≤ exp (-w.T ^ 2 - exp (cost w.t))) :
    ‖paint g w j y - paint g w j z‖ ≤ exp (-w.T ^ 2 / 2) := by
  have freq : 1 + |w.t| ≤ exp (exp (cost w.t)) := by
    rw [exp_cost, logCost]
    calc
      _ ≤ exp (log (2 + |w.t|)) := by rw [exp_log (by positivity)]; linarith
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  unfold paint
  rw [← Finset.sum_sub_distrib]
  refine (sum_fin_bound hk (u := (exp (cost w.t) + w.q + (-w.T ^ 2 - exp (cost w.t))) +
    (-β * w.T - cost w.t - 110 * w.q)) ?_).trans ?_
  · intro i
    rw [← sub_mul]
    refine mul_bound ((atom_move g _ _ _ _ _).trans ?_) (w.coeff ..)
    rw [exp_add, exp_add]
    gcongr
  · rw [exp_le_exp]
    have : 2 * (-β) ≤ w.T := by linarith only [hT, neg_le_abs β]
    have hT' : 0 ≤ w.T := by linarith only [hT, abs_nonneg β]
    linarith only [cost_nonneg w.t, hq, mul_le_mul_of_nonneg_right this hT']

/-- A qualifying family of filtered signals provides mesh-stable lanes. -/
private theorem paint_lanes {α : ℝ} (g : Profile a (α - 1 / 2) R)
    (H : Problem (α - 1 / 2) cost (family g))
    (k : ℕ) (hk : 0 < k) :
    ∃ μ : ℝ, 1 ≤ μ ∧ ∀ C : ℝ, 2 ≤ C → ∃ T q l : ℝ,
      C ≤ T ∧ C * log T ≤ q ∧ C * q ≤ T ∧ 0 ≤ l ∧ l ≤ T / 2 - 100 * q ∧
      Nonempty (Lanes α a k μ T q l) := by
  refine ⟨max 1 (g.radius + k), le_max_left .., fun C hC => ?_⟩
  let D := max (max C (2 * |α - 1 / 2|)) (max (g.K : ℝ) k)
  obtain ⟨w, hT, hq⟩ := H.interpolation hk hC D
  have q₀ : 0 ≤ w.q :=
    le_trans (by unfold D; positivity) hq
  have hq' : D ≤ exp w.q := by linarith only [hq, add_one_le_exp w.q]
  simp only [D, max_le_iff] at hT hq'
  refine ⟨w.T, w.q, cost w.t, hT.1.1, w.lower, w.upper, cost_nonneg _, w.cost, ?_⟩
  obtain ⟨hK, hk'⟩ := hq'.2
  refine ⟨⟨paint g w, fun j y hy => paint_support g w j y
    ((le_max_right ..).trans_lt hy), ?_, paint_mesh g w hK hk' q₀ hT.1.2, ?_⟩⟩
  · intro j y
    rw [← neg_sub α]
    exact paint_bound g w hK hk' q₀ j y
  · intro i u hu
    refine ⟨osc (w.t * u), osc_norm _, fun j => ?_⟩
    rw [response,
      show (if i = j then osc (w.t * u) else 0) = osc (w.t * u) * (if i = j then 1 else 0) by
        split_ifs <;> simp,
      ← mul_sub, norm_mul, osc_norm, one_mul]
    exact w.peak i j u hu

end Peaks

/-- Extract peak lanes by weighted determinant maximization. -/
public theorem peaks : Peaks := by
  intro Φ α a ha hf hp hne
  obtain ⟨_, -, ha⟩ := ha
  obtain ⟨_, g, h⟩ := Peaks.has_problem hf hp ha hne
  exact Peaks.paint_lanes g h

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
