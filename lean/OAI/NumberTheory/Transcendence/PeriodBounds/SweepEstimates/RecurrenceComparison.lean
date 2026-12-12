module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.FiniteBarycenters

/-!
# Approximate sweeping by recurrence comparison

*Arithmetic estimates* §G4. Test the predicted profile directly in the recurrence against
exact CAT barycenters; residual calculation in Gradient.
 Contrast the discrete Green function approach in *Arithmetic estimates*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter MeasureTheory
open scoped unitInterval ENNReal
open scoped Topology

-- Local three-point law; cf. PMF integrals also used in OAI.NumberTheory.Transcendence.Exponential.Flow.Discrepancy.
def weights (d : ℝ) : Fin 3 → ℝ :=
  ![1, 1, d^2]

private theorem weight_nonneg (d : ℝ) (i : Fin 3) : 0 ≤ weights d i / (2 + d^2) := by
  apply div_nonneg _ (by positivity)
  fin_cases i <;> simp [weights, sq_nonneg]

def triad (d : ℝ) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (weights d i / (2 + d^2))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg d i), Fin.sum_univ_three,
        ← add_div, ← add_div]
    change ENNReal.ofReal ((1+1+d^2)/(2+d^2)) = 1
    rw [one_add_one_eq_two, div_self (by positivity), ENNReal.ofReal_one])

private theorem integral_triad (d : ℝ) (f : Fin 3 → ℝ) :
    ∫ i, f i ∂(triad d).toMeasure = (f 0 + f 1 + d^2 * f 2)/(2 + d^2) := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [triad, PMF.ofFintype_apply, ENNReal.toReal_ofReal (weight_nonneg _ _), smul_eq_mul]
  change 1 / _ * _ + 1 / _ * _ + d^2 / _ * _ = _
  ring

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

def Triad (d : ℝ) (a b c x : M) : Prop :=
  ArithmeticOrbits (triad d).toMeasure ![a,b,c] x

variable [Space M] [CompleteSpace M] [Space N] [CompleteSpace N]
    {a b c x a' b' c' x' : M} {d : ℝ}

theorem Triad.of_bound (h : ∀ y : M,
    0 ≤ (dist a y ^ 2 - dist a x ^ 2) + (dist b y ^ 2 - dist b x ^ 2) +
      d^2 * (dist c y ^ 2 - dist c x ^ 2)) :
    Triad d a b c x := by
  have hf : IsL1 (triad d).toMeasure ![a,b,c] :=
    ⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, fun _ => Integrable.of_finite⟩
  refine ⟨hf, hf.eq_bary fun y => ?_⟩
  rw [integral_triad]
  exact div_nonneg (h y) (by positivity)

theorem Triad.map (hx : Triad d a b c x) {g : M → N} (h : Isometry g) :
    Triad d (g a) (g b) (g c) (g x) := by
  rw [Triad, show ![g a, g b, g c] = fun i => g (![a,b,c] i) by
      funext i; fin_cases i <;> rfl]
  exact ArithmeticOrbits.map hx h

private theorem Triad.compare (hx : Triad d a b c x) (hy : Triad d a' b' c' x') :
    (2 + d^2) * dist x x' ≤ dist a a' + dist b b' + d^2 * dist c c' := by
  have h := ArithmeticOrbits.compare hx hy
  rw [integral_triad, le_div_iff₀' (by positivity)] at h
  exact h

private theorem maximum {a C h : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (b : BddAbove (Set.range f))
    (r : ∀ s, (2+a)*f s ≤ f (s+h) + f (s-h) + a*C) (s : ℝ) :
    f s ≤ C := by
  let D := ⨆ t, f t
  have u t : f t ≤ D := le_ciSup b t
  have e : D ≤ (D + D + a*C) / (2+a) :=
    ciSup_le fun t => (le_div_iff₀' (by positivity)).mpr
      ((r t).trans (add_le_add_left (add_le_add (u _) (u _)) _))
  rw [le_div_iff₀' (by positivity)] at e
  apply (u s).trans
  exact le_of_mul_le_mul_left (by linarith only [e]) ha

open AmbientSpace

variable [Digit] [AmbientFacts] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {R k : ℝ}

private theorem triad_daub (a b c x : Trace)
    (hx : ∀ j, (2 + d^2) * x j = a j + b j + d^2 * c j) (n : ℕ) :
    Triad d (daub A t a n) (daub A t b n) (daub A t c n) (daub A t x n) := by
  rw [Triad, show ![daub A t a n, daub A t b n, daub A t c n] =
      fun i => daub A t (![a,b,c] i) n by funext i; fin_cases i <;> rfl]
  refine mean_daub A t _ x n (fun _ => Integrable.of_finite) (fun j => ?_)
  rw [integral_triad, eq_div_iff (by positivity), mul_comm]
  exact hx j

/-- Comparison to any family satisfying the barycentric resolvent recurrence.
Source `f`, candidate `z`. -/
theorem waving {C : ℝ} (hR : 2 < R) (hk : 0 < k) (f : ℝ → AmbientSpace A t TwoWire)
    (source : ∀ s, ∀ᶠ n in atTop, dist (f s) (daub A t (wave t (wash R) k s) n) ≤ C) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (z : ℝ → AmbientSpace A t TwoWire) (B : ℝ),
      (∀ s, Triad (h/k) (z (s+h)) (z (s-h)) (f s) (z s)) →
      (∀ s, dist (z s) (f s) ≤ B) →
      ∀ s, dist (z s) (paint A t (traceAt t R k s)) ≤ C + (layerBond t + 1) := by
  have lim : Tendsto (fun h => h/k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [zero_div] using (continuousAt_id' (y := (0:ℝ))).tendsto.div_const k
    · filter_upwards [self_mem_nhdsWithin] with _ hh using div_pos hh hk
  filter_upwards [lim.eventually (residual_daubs t A hR hk), self_mem_nhdsWithin]
    with h res hh z B eq bound
  change 0 < h at hh
  have lp s := tendsto_const_nhds (x := z s) |>.dist (daub_tendsto A (trace_l2 t hR hk s))
  apply maximum (a := (h/k)^2) (h := h) (by positivity)
  · obtain ⟨D, hD⟩ := trace_daubs t A hR hk
    refine ⟨B + C + D, ?_⟩
    rintro _ ⟨s, rfl⟩
    apply le_of_tendsto (lp s)
    filter_upwards [source s] with n hn
    exact (dist_triangle4 ..).trans
      (add_le_add (add_le_add (bound s) hn) ((dist_comm ..).trans_le (hD s n)))
  · intro s
    apply le_of_tendsto_of_tendsto ((lp s).const_mul _) (((lp _).add (lp _)).add_const _)
    filter_upwards [source s] with n hn
    have recn := (eq s).compare (triad_daub _ _ _ _ (residual_recurrence t R hh hk s) n)
    exact recn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((dist_triangle ..).trans (add_le_add hn ((dist_comm ..).trans_le (res s n))))
      (sq_nonneg _)))

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
