module

public import OAI.NumberTheory.Langlands.GaussianPair
public import OAI.NumberTheory.Langlands.Normal.Gaussian
import OAI.NumberTheory.Langlands.Lot

/-!
# Comparing neighboring samples by an exponential tilt

For jointly Gaussian centered scores `X,Y` of common variance `p²`,
the miss probability `Pr[X≥t, Y<u]` admits a simple bound by
Markov's inequality with weight `exp(a*(u-Y))` against `1[X≥t]`;
the pair tilt turns the integral into a Gaussian tail.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open ProbabilityTheory _root_.MeasureTheory Set Real

variable {μ : Measure (ℝ × ℝ)} {v c t u a : ℝ}

private lemma marked (h : GaussianPair μ v v c) (ha : 0 ≤ a) :
    μ.real (Ici t ×ˢ Iio u) ≤ exp (a*u + a^2*v/2) *
      (gaussianReal 0 v.toNNReal).real (Ici (t+a*c)) := by
  let := h.prob
  let f (x : ℝ × ℝ) := 0*x.1 + (-a)*x.2
  let b := a^2*v/2
  have hz : ∫ x, exp (f x) ∂μ = exp b := by
    simpa [b, f] using h.mgf 0 (-a)
  have hshift :
      (gaussianReal 0 v.toNNReal).real (Ici (t+a*c)) =
      (μ.tilted f).real (Prod.fst ⁻¹' Ici t) := by
    rw [←map_measureReal_apply measurable_fst measurableSet_Ici, h.tilted_map_fst 0 (-a),
      zero_mul, ←gaussianReal_map_add_const, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x
    simp only [mem_Ici, mem_preimage, neg_mul]
    constructor <;> intro <;> linarith
  rw [hshift, Measure.real, Measure.real, tilted_apply_eq_ofReal_integral,
    hz, ENNReal.toReal_ofReal (integral_nonneg (by intro; positivity)),
    ←integral_const_mul]
  have hi : Integrable (fun x => exp (a*u+b) * (exp (f x) / exp b)) μ :=
    ((h.integrable_exp 0 (-a)).div_const _).const_mul _
  refine le_trans ?_ (setIntegral_mono_set (s := Ici t ×ˢ Iio u)
    hi.integrableOn (Filter.Eventually.of_forall (fun _ => by dsimp; positivity))
    (Filter.Eventually.of_forall (fun _ hx => hx.1)))
  have := setIntegral_mono_on (integrable_const (1:ℝ)).integrableOn hi.integrableOn
      (measurableSet_Ici.prod measurableSet_Iio : MeasurableSet (Ici t ×ˢ Iio u))
      (fun x hx => by
        rw [←exp_sub, ←exp_add, one_le_exp_iff]
        have : x.2 < u := hx.2
        dsimp [f]
        linarith [mul_le_mul_of_nonneg_left this.le ha])
  simpa [Measure.real,b] using this

open _root_.OAI.NumberTheory.Langlands.Normal

variable {p : ℝ}

/-- The tilt bound with a free parameter. -/
theorem miss (hp : 0 < p) (h : GaussianPair μ (p^2) (p^2) c)
    (ha : 0 ≤ a) (s r : ℝ) :
    μ.real (Ici (p^2+s) ×ˢ Iio (p^2+r)) ≤
      leading p * exp (-s) *
        (exp (a*(r-s) + a*(1+a)*(p^2-c))/(1+a)) := by
  refine (marked h ha).trans ?_
  rw [gaussian_sq_Ici hp]
  let q := (1+a)*p
  let t := (1+a)*(p^2+s+a*c)-q^2
  have he : (p^2+s+a*c)/p = (q^2+t)/q := by
    unfold q t
    field_simp
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left
    (tail_peak (p := q) (by unfold q; positivity) _) (exp_pos _).le) ?_
  apply le_of_eq
  unfold leading density q t
  field_simp
  repeat' rw [←exp_add]
  congr 1
  dsimp [q]
  ring

/-- Uniform linear estimate, with any positive distance bound. -/
theorem miss_same (hp : 0 < p) (h : GaussianPair μ (p^2) (p^2) c)
    {d : ℝ} (hd : 0 < d) (hi : p^2+p^2-2*c ≤ d^2) (s : ℝ) :
    μ.real (Ici (p^2+s) ×ˢ Iio (p^2+s)) ≤ leading p * exp (-s) * (3*d) := by
  have hp' := leading_pos hp
  rcases le_total d 1 with h₁ | h₁
  · refine (miss hp h (a := d⁻¹) (by positivity) s s).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sub_self, mul_zero, zero_add, div_le_iff₀ (by positivity)]
    calc
      _ ≤ exp 1 := by
        apply exp_le_exp.mpr
        calc
          _ ≤ d⁻¹*(1+d⁻¹)*(d^2/2) := by gcongr; linarith
          _ = (d+1)/2 := by field_simp
          _ ≤ 1 := by linarith
      _ ≤ 3 := (exp_bound' zero_le_one le_rfl Nat.zero_lt_one).trans (by norm_num)
      _ ≤ _ := by rw [mul_add, mul_assoc, mul_assoc 3 d, mul_inv_cancel₀ hd.ne']; linarith
  · refine (miss hp h (le_refl 0) s s).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp; linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
