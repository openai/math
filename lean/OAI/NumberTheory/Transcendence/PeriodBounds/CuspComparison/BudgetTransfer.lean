module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CentralLength
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CircleInterpolation

/-! # Transporting disk moments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {ι X : Type} [Fintype ι]
variable {τ : ℍ} {β : Plane ℝ} {k R : ℝ} {x : ι → ℂ}
    {v : Voyage τ β k R x} {C ε P : ℝ}

lemma simple_knot {Y : Type*} [MetricSpace Y] (v : Voyage τ β k R x)
    (f : (ι → Plane ℤ) → Y) : Simple (fun ζ => f (v.knot ζ)) :=
  simple_post v.knot_finite
    (fun _ => (v.knot_meas (measurableSet_singleton _)).nullMeasurableSet) f

def nodes (v : Voyage τ β k R x) (ζ : Circle) (i : ι) :=
  knotPoint τ β (v.knot ζ i)

lemma last_budget (h : Fair v C ε) (i : ι) :
    Budget (fun ζ => ‖v.last ζ i‖ ^ 2) (C*k) := by
  apply Budget.of_integral _ (h.last_sq i)
  obtain ⟨a,b⟩ := (isBounded_iff_forall_norm_le.mp v.last_bounded)
  refine (integrable_const (a^2)).mono'
    (((measurable_pi_apply i).comp v.last_meas).norm.pow_const _).aestronglyMeasurable
      (.of_forall fun ζ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans
    (b _ (Set.mem_range_self ζ))) _

/-- Affine rereading at a new scale. -/
def recast (P : ℝ) (f : X → ι) (e : X → ℂ) (y : ι → ℂ) (i : X) :=
  e i + y (f i) / P

variable {f : X → ι} {e : X → ℂ}

omit [Fintype ι] in
lemma recast_dist (hP : 1 ≤ P) (y z : ι → ℂ) (i : X) :
    dist (recast P f e y i) (recast P f e z i) ≤ dist (y (f i)) (z (f i)) := by
  rw [recast,recast,dist_add_left,dist_eq_norm,← sub_div,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
  exact div_le_self dist_nonneg hP

lemma lake_margin (hk : 1 ≤ k) : holeRadius 2 k < Real.exp (-k) :=
  Real.exp_lt_exp.mpr (by linarith)

lemma recast_hit (hP : 1 ≤ P) (hk : 1 ≤ k) {ζ} (s : ζ ∈ v.hit) (i : X) :
    dist (recast P f e (v.last ζ) i) (recast P f e (nodes v ζ) i) ≤ Real.exp (-k) :=
  (recast_dist hP ..).trans ((v.success ζ s _).trans (lake_margin hk).le)

lemma recast_lip [Fintype X] (hP : 1 ≤ P) : LipschitzWith 1 (recast P f e) :=
  LipschitzWith.of_dist_le_mul fun y z => by
    rw [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    exact fun i => (recast_dist hP ..).trans (dist_le_pi_dist ..)

lemma recast_diff [Fintype X] : Differentiable ℂ (recast P f e) := by
  unfold recast
  fun_prop

lemma recast_hol [Fintype X] :
    DifferentiableOn ℂ (recast P f e ∘ v.ship) (Metric.ball 0 1) := by
  exact recast_diff.comp_differentiableOn v.holo

def packet (s C M : ℝ) := 2*(M^2 + max 0 C * s)

lemma rate_packet {s : ℝ} (hk : 1 ≤ k) (hs : k / P^2 ≤ s)
    {u : Circle → ℝ} (b : Budget u (C*k)) :
    Budget (fun ζ => u ζ / P^2) (max 0 C * s) := by
  simp_rw [div_eq_inv_mul]
  refine (b.mul (by positivity)).weaken ?_
  rw [mul_left_comm, ← div_eq_inv_mul]
  exact mul_le_mul (le_max_right ..) hs (by positivity) (le_max_left ..)

omit [Fintype ι] in
lemma recast_fare {bdy : Circle → ι → ℂ}
    (h : ∀ i, Budget (fun ζ => ‖bdy ζ i‖ ^ 2) (C*k))
    (hk : 1 ≤ k) {s M : ℝ}
    (hs : k / P^2 ≤ s) (b : ∀ i, ‖e i‖ ≤ M) (i : X) :
    Budget (fun ζ => ‖recast P f e (bdy ζ) i‖ ^ 2) (packet s C M) := by
  refine (((Budget.const _).add (rate_packet hk hs (h (f i)))).mul
    (by norm_num)).mono fun ζ => ?_
  rw [← sq_abs P, ← Real.norm_eq_abs, ← Complex.norm_real, ← div_pow, ← norm_div]
  let z : ℂ := bdy ζ (f i) / P
  change ‖e i + z‖ ^ 2 ≤ 2 * (M^2 + ‖z‖^2)
  nlinarith [b i, norm_nonneg (e i), norm_add_le (e i) z, norm_nonneg (e i + z),
    sq_nonneg (‖e i‖ - ‖z‖)]

lemma recast_budget (h : Fair v C ε) (hk : 1 ≤ k) {s M : ℝ}
    (hs : k / P^2 ≤ s) (b : ∀ i, ‖e i‖ ≤ M) (i : X) :
    Budget (fun ζ => ‖recast P f e (v.last ζ) i‖ ^ 2) (packet s C M) :=
  recast_fare (last_budget h) hk hs b i

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
