module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Reading off moments from calls

A pointwise ultralimit of hinge averages with bounded second moments
is integrable on the positive half-line. The integral is bounded by
half the positive-part second moment limit. Equality holds given
bounded fourth moments (uniform integrability).

Method: the limit of the second-order hinge spline is differentiable,
directly by the polynomial tangent inequalities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Filter Set MeasureTheory
open scoped BigOperators Topology

variable {ι : Type*} {J : ι → Type*} [∀ i, Fintype (J i)]

/-- Pointwise hinge law, with a loose boundedness condition that does not
exclude escape of second moment. -/
structure HingeLaw (u : Ultrafilter ι) (s : ∀ i, J i → ℝ) (f : ℝ → ℝ) : Prop where
  lim (r : ℝ) : Tendsto (fun i => 𝔼 j, max (s i j - r) 0) u (𝓝 (f r))
  bdd : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C

namespace HingeLaw

variable {u : Ultrafilter ι} {s : ∀ i, J i → ℝ} {f : ℝ → ℝ}

def upper (u : Ultrafilter ι) (s : ∀ i, J i → ℝ) (r : ℝ) :=
  limUnder u (fun i => 𝔼 j, (max (s i j - r) 0)^2)

lemma nonneg (h : HingeLaw u s f) (r : ℝ) : 0 ≤ f r :=
  ge_of_tendsto' (h.lim r) fun _ => Finset.expect_nonneg fun _ _ => le_max_right ..

lemma anti (h : HingeLaw u s f) : Antitone f := fun a b e =>
  le_of_tendsto_of_tendsto' (h.lim b) (h.lim a) fun _ =>
    Finset.expect_le_expect fun _ _ => by gcongr

variable [∀ i, Nonempty (J i)]

lemma tendsto_upper (h : HingeLaw u s f) (r : ℝ) :
    Tendsto (fun i => 𝔼 j, (max (s i j - r) 0)^2) u (𝓝 (upper u s r)) := by
  obtain ⟨C,b⟩ := h.bdd
  let p i := 𝔼 j, (max (s i j - r) 0)^2
  have m : ∀ᶠ i in u, p i ∈ Icc 0 (2*(C + r^2)) := by
    filter_upwards [b] with i hi
    refine ⟨Finset.expect_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    calc
      _ ≤ 𝔼 j, 2 * ((s i j)^2 + r^2) := by
        apply Finset.expect_le_expect
        intro j _
        rcases max_choice (s i j-r) 0 with e|e <;> rw [e] <;> nlinarith [sq_nonneg (s i j+r)]
      _ ≤ _ := by simpa [← Finset.mul_expect, Finset.expect_add_distrib]
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map p) m
  change Tendsto p u (𝓝 c) at hc
  rwa [upper, hc.limUnder_eq]

lemma upper_nonneg (h : HingeLaw u s f) (r : ℝ) : 0 ≤ upper u s r :=
  ge_of_tendsto' (h.tendsto_upper r) fun _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

private lemma tangent (x t r : ℝ) :
    |max (x-t) 0 ^ 2 - max (x-r) 0 ^ 2 - (t-r)*(-2 * max (x-r) 0)| ≤ (t-r)^2 := by
  rcases le_total (x-t) 0 with h|h <;> rcases le_total (x-r) 0 with g|g <;>
    simp only [max_eq_left, max_eq_right, h, g] <;> rw [abs_le] <;>
    constructor <;> nlinarith [sq_nonneg (t-r), sq_nonneg (x-r), sq_nonneg (x-t)]

lemma hasDerivAt_upper (h : HingeLaw u s f) (r : ℝ) :
    HasDerivAt (upper u s) (-2 * f r) r := by
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  filter_upwards [Metric.ball_mem_nhds r hc] with t ht
  rw [smul_eq_mul, Real.norm_eq_abs]
  refine le_trans (b := (t-r)^2) ?_ ?_
  · apply le_of_tendsto' (((h.tendsto_upper t).sub (h.tendsto_upper r)).sub
        (((h.lim r).const_mul _).const_mul _)).abs
    intro i
    rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_sub_distrib,
      ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le ..).trans ((Finset.expect_le_expect fun _ _ =>
      tangent ..).trans (by simp))
  · rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp ht).le (abs_nonneg _)

lemma diff (h : HingeLaw u s f) (r t : ℝ) :
    2 * ∫ x in r..t, f x = upper u s r - upper u s t := by
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := t)
    (fun x _ => h.hasDerivAt_upper x) (h.anti.intervalIntegrable.const_mul _)
  rw [intervalIntegral.integral_const_mul] at l
  linarith

lemma integrable (h : HingeLaw u s f) (r : ℝ) : IntegrableOn f (Ioi r) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (upper u s r / 2) r
    (fun _ => h.anti.intervalIntegrable.1) tendsto_id ?_
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (h.nonneg ..)]
  exact Eventually.of_forall fun t => by linarith [h.diff r t, h.upper_nonneg t]

lemma integral_le (h : HingeLaw u s f) (r : ℝ) :
    2 * ∫ x in Ioi r, f x ≤ upper u s r :=
  le_of_tendsto' ((intervalIntegral_tendsto_integral_Ioi r (h.integrable r)
    tendsto_id).const_mul 2) fun t => by
      rw [h.diff]; exact sub_le_self _ (h.upper_nonneg t)

lemma integral_eq (h : HingeLaw u s f)
    (h4 : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^4 ≤ C) (r : ℝ) :
    2 * ∫ x in Ioi r, f x = upper u s r := by
  obtain ⟨C,b⟩ := h4
  have l : Tendsto (upper u s) atTop (𝓝 0) := by
    have d : Tendsto (fun x : ℝ => C / x^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    refine squeeze_zero' (.of_forall h.upper_nonneg) ?_ d
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ (by positivity)]
    apply le_of_tendsto ((h.tendsto_upper t).mul_const _)
    filter_upwards [b] with i hi
    rw [Finset.expect_mul]
    refine (Finset.expect_le_expect fun j _ => ?_).trans hi
    rcases le_total (s i j) t with e|e
    · rw [max_eq_right (sub_nonpos.mpr e), sq, zero_mul, zero_mul]
      positivity
    · rw [show 4 = 2 + 2 from rfl, pow_add]
      gcongr
      exact max_le (by linarith) (by linarith)
  have m := (intervalIntegral_tendsto_integral_Ioi r (h.integrable r)
    tendsto_id).const_mul 2
  simp only [id_eq, h.diff] at m
  simpa using tendsto_nhds_unique m (l.const_sub _)

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] {x y : X}

lemma tendsto_second {g} (h : HingeLaw u s f) (k : HingeLaw u (-s) g) :
    Tendsto (fun i => 𝔼 j, (s i j)^2) u (𝓝 (upper u s 0 + upper u (-s) 0)) := by
  apply ((h.tendsto_upper 0).add (k.tendsto_upper 0)).congr
  intro i
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro j _
  simp only [sub_zero, Pi.neg_apply]
  rcases le_total 0 (s i j) with e|e
  · simp [max_eq_left e, max_eq_right (neg_nonpos.mpr e)]
  · simp [max_eq_right e, max_eq_left (neg_nonneg.mpr e)]

lemma dist_sq_le (h : HingeLaw u s (call x y)) (k : HingeLaw u (-s) (call y x))
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x y ^ 2 ≤ C := by
  rw [dist_sq_tail, tail_sq, tail_sq]
  exact (add_le_add (h.integral_le 0) (k.integral_le 0)).trans
    (le_of_forall_pos_le_add fun ε he => le_of_tendsto (h.tendsto_second k) (b ε he))

lemma tendsto_dist_sq (h : HingeLaw u s (call x y)) (k : HingeLaw u (-s) (call y x))
    (h4 : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^4 ≤ C) :
    Tendsto (fun i => 𝔼 j, (s i j)^2) u (𝓝 (dist x y ^ 2)) := by
  rw [dist_sq_tail, tail_sq, tail_sq, h.integral_eq h4,
    k.integral_eq (by simpa [Even.neg_pow (show Even 4 by decide)])]
  exact h.tendsto_second k
