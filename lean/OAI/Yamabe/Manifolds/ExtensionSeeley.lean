module

public import OAI.Yamabe.Manifolds.ExtensionJet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

namespace OAI

/-!
# The local extension engine

To extend across one planar face, keep the function on the positive side;
on the negative side (height `t < 0`) take
`∑ i, weight i • χ(b² t) • f (sample b x)`
with `b = node i ≤ -1`, cutoff `χ`, and sample obtained by moving in the
inward direction to height `b t`. Here `f` can belong to a parametric family.

As `t → 0`, the cutoff condition `|b² t| ≤ 1` implies that `b t → 0`
uniformly: the dependence on the input is *germ local*. Compose the jet of
`(x,r) ↦ χ(r) • f x` with affine maps `x ↦ (sample b x, b² t)`, so we have
local bounds growing only polynomially in `b`. The weights are summable
against such growth. At the face the cutoff is flat; the affine pullbacks
give the original jet after summation, because the weights reproduce the
value at `1` for every polynomial in `b`. Off the face the sums are locally
finite; no completeness of the codomain is needed.

See `Face.parametric_reflect` for a statement with the geometric domain conditions.
-/

/-!
# A signed measure on a discrete sequence of negative numbers

Choose nodes ≤ −1 escaping to −∞ and weights integrating all monomials
to 1. Add finite blocks successively, correcting one degree at a time;
dilate the nodes so contribution to *lower* absolute moments is tiny.
-/

noncomputable section
namespace Yamabe.Manifolds.Seeley
open Filter Topology

public abbrev Index := Σ n : ℕ, Fin (n + 1)

structure MomentBlock (n : ℕ) where
  node : Fin (n + 1) → ℝ
  weight : Fin (n + 1) → ℝ
  node_le (i) : node i ≤ -(n + 1 : ℝ)
  lower_moments_vanish (k : ℕ) (hk : k < n) : ∑ i, weight i * node i ^ k = 0
  absolute_moment_bound (k : ℕ) (hk : k < n) :
    ∑ i, |weight i| * |node i| ^ k ≤ (1 / 2 : ℝ) ^ n

def moment {n : ℕ} (B : MomentBlock n) (k : ℕ) := ∑ i, B.weight i * B.node i ^ k

lemma exists_momentBlock (n : ℕ) (m : ℝ) : ∃ B : MomentBlock n, moment B n = m := by
  let v (i : Fin (n+1)) : ℝ := -(i.val + 1 : ℝ)
  have hv (i) : v i ≤ -1 := by simp [v]
  have hu : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    simpa [v, Fin.val_inj] using h
  obtain ⟨w, hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu
    (fun i => if i.val = n then m else 0)
  let S := ∑ i, |w i| * |v i| ^ n
  obtain ⟨r, hr⟩ := exists_gt (max (n + 1 : ℝ) (S / (1/2 : ℝ)^n))
  obtain ⟨hrn, hrS⟩ := max_lt_iff.mp hr
  have hr : 0 < r := lt_trans (by positivity) hrn
  have hv' (i) : r * v i ≤ -(n + 1 : ℝ) := calc
    _ ≤ r * (-1) := mul_le_mul_of_nonneg_left (hv i) hr.le
    _ ≤ _ := by simpa using hrn.le
  have hmoment (k : ℕ) (hk : k ≤ n) :
      ∑ i, (w i / r^n) * (r * v i)^k = if k = n then m else 0 := calc
    _ = (r^k / r^n) * ∑ i, w i * v i ^ k := by
      rw [Finset.mul_sum]
      congr 1; ext i; rw [mul_pow]; ring
    _ = _ := by
      have hwk : ∑ i, w i * v i ^ k = if k = n then m else 0 :=
        congrFun hw ⟨k, by omega⟩
      rw [hwk]
      split
      · subst k; rw [div_self (by positivity), one_mul]
      · rw [mul_zero]
  refine ⟨⟨fun i => r * v i, fun i => w i / r^n, hv',
    fun k hk => (hmoment k hk.le).trans (ite_eq_right hk.ne), ?_⟩,
    (hmoment n le_rfl).trans (ite_eq_left rfl)⟩
  intro k hk
  rw [← mul_le_mul_iff_left₀ hr]
  calc
    _ ≤ ∑ i, |w i| * |v i| ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hrv : r ≤ |r * v i| := by
        rw [abs_mul, abs_of_pos hr]
        exact le_mul_of_one_le_right hr.le ((le_abs.mpr (.inr (by linarith [hv i]))))
      calc
        _ ≤ |w i / r^n| * |r * v i| ^ (k+1) := by
          rw [pow_succ, ← mul_assoc]
          gcongr
        _ ≤ |w i / r^n| * |r * v i| ^ n := by
          gcongr; exact le_trans (by linarith) hrv
          exact hk
        _ = _ := by
          rw [abs_div, abs_pow, abs_mul, mul_pow, abs_of_pos hr]
          field_simp
    _ ≤ _ := (div_lt_iff₀' (by positivity)).mp hrS |>.le

def momentBlock (n : ℕ) : MomentBlock n :=
  (exists_momentBlock n (1 - ∑ i : Fin n, moment (momentBlock i) n)).choose
termination_by n
decreasing_by all_goals exact Fin.isLt _

public def node (i : Index) := (momentBlock i.1).node i.2
public def weight (i : Index) := (momentBlock i.1).weight i.2

public theorem node_le (i : Index) : node i ≤ -1 :=
  ((momentBlock _).node_le _).trans (neg_le_neg (le_add_of_nonneg_left (by positivity)))

public theorem one_le_abs_node (i : Index) : 1 ≤ |node i| :=
  (le_neg.mpr (node_le i)).trans (neg_le_abs _)

public theorem eventually_abs_node (a : ℝ) : ∀ᶠ i in cofinite, a ≤ |node i| := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  let I : Finset Index := (Finset.range n).sigma fun _ => Finset.univ
  suffices h : ∀ i ∉ I, a ≤ |node i| from
    I.finite_toSet.subset (fun i hi => by_contra fun h' => hi (h i h'))
  intro i hi
  have hn' : n ≤ i.1 := by simpa [I] using hi
  exact hn.le.trans <| (Nat.cast_le.mpr hn').trans <| (le_add_of_nonneg_right zero_le_one).trans
    ((le_neg.mpr ((momentBlock _).node_le _)).trans (neg_le_abs _))

public theorem summable_abs (k : ℕ) :
    Summable fun i => |weight i| * |node i| ^ k := by
  refine (summable_sigma_of_nonneg (by intro; positivity)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  have hs : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [tsum_fintype, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact (momentBlock n).absolute_moment_bound k hn

/-- Exact moment identities of every order. -/
public theorem hasSum_moment (k : ℕ) : HasSum (fun i => weight i * node i ^ k) 1 := by
  have hs : Summable (fun i => weight i * node i ^ k) :=
    (summable_abs k).of_norm_bounded (fun i => by simp)
  suffices (∑' i, weight i * node i ^ k) = 1 from this ▸ hs.hasSum
  rw [hs.tsum_sigma]
  simp only [tsum_fintype]
  change ∑' n, moment (momentBlock n) k = 1
  rw [tsum_eq_sum (s := Finset.range (k+1)), Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range]
  · conv_lhs => rhs; rw [momentBlock, (exists_momentBlock k _).choose_spec]
    exact add_sub_cancel _ _
  · exact fun n hn => (momentBlock n).lower_moments_vanish k (by simpa using hn)

end Yamabe.Manifolds.Seeley
end

/-!
# Affine samples across a face
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Seeley
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

/-- Signed height and an inward vector along which to reflect. -/
structure Face (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  heightFunction : E →ᴬ[ℝ] ℝ
  transverseVector : E
  deriv_heightFunction : heightFunction.contLinear transverseVector = 1

namespace Face

variable (D : Face E) {x : E}

def vertical : E →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight D.transverseVector).toContinuousAffineMap.comp D.heightFunction

def sample (b : ℝ) : E →ᴬ[ℝ] E :=
  ContinuousAffineMap.id ℝ E + (b - 1) • D.vertical

theorem sample_eq (b : ℝ) (x : E) :
    D.sample b x = x + ((b - 1) * D.heightFunction x) • D.transverseVector := by
  rw [mul_smul]; rfl

theorem heightFunction_sample (b : ℝ) (x : E) : D.heightFunction
    (D.sample b x) = b * D.heightFunction x := by
  have step (w : E) : D.heightFunction (w + x) = D.heightFunction.contLinear w + D.heightFunction x := D.heightFunction.map_vadd _ _
  rw [sample_eq, add_comm, step, map_smul, D.deriv_heightFunction, smul_eq_mul]
  ring

def lift (b : ℝ) : E →ᴬ[ℝ] E × ℝ :=
  (D.sample b).prod (b^2 • D.heightFunction)

theorem lift_eq (b : ℝ) (x : E) :
    D.lift b x = (D.sample b x, b^2 * D.heightFunction x) := rfl

theorem lift_face (b : ℝ) (hx : D.heightFunction x = 0) : D.lift b x = (x, 0) := by
  simp [lift_eq, sample_eq, hx]

theorem sample_linear (b : ℝ) :
    (D.sample b).contLinear =
      (ContinuousLinearMap.id ℝ E - D.vertical.contLinear) + b • D.vertical.contLinear := by
  change ContinuousLinearMap.id ℝ E + (b - 1) • D.vertical.contLinear = _
  rw [sub_smul, one_smul]
  abel

theorem lift_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ |b| →
    ‖(D.lift b).contLinear‖ ≤ |b| ^ 2 * C := by
  let A := ContinuousLinearMap.id ℝ E - D.vertical.contLinear
  refine ⟨max (‖A‖ + ‖D.vertical.contLinear‖) ‖D.heightFunction.contLinear‖, by positivity, ?_⟩
  intro b hb
  change ‖(D.sample b).contLinear.prod (b^2 • D.heightFunction.contLinear)‖ ≤ _
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, sample_linear, norm_smul, Real.norm_eq_abs, abs_pow,
      mul_max_of_nonneg _ _ (sq_nonneg |b|)]
  apply max_le_max _ le_rfl
  rw [mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hb))
    (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))

end Face

/-- The shrinking support mechanism: as the extension point approaches
the face, even the samples of very high dilation stay local. -/
theorem small_height {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b : ℝ, |b^2 * t| ≤ 2 → b * t ∈ s := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r^2 / 2 by positivity)] with t ht b hb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  apply hr'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have he : |b * t| ^ 2 < r ^ 2 := calc
    _ = |b^2 * t| * |t| := by rw [abs_mul, abs_mul, abs_pow]; ring
    _ ≤ 2 * |t| := by gcongr
    _ < _ := by linarith
  exact lt_of_pow_lt_pow_left₀ _ hr.le he

theorem Face.locality (D : Face E) {x : E} (hx : D.heightFunction x = 0) {s : Set E} (hs : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ b : ℝ, |b^2 * D.heightFunction y| ≤ 2 → D.sample b y ∈ s := by
  have hc : Continuous (fun z : E × ℝ => z.1 + (z.2 - D.heightFunction z.1) • D.transverseVector) :=
    continuous_fst.add ((continuous_snd.sub (D.heightFunction.continuous.comp continuous_fst)).smul continuous_const)
  obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp
    (hc.continuousAt (x := (x, 0)) (show s ∈ _ by simpa [hx]))
  have ht := D.heightFunction.continuous.continuousAt (x := x)
  rw [ContinuousAt, hx] at ht
  filter_upwards [hu, ht.eventually (small_height hv)] with y hy ht' b hb
  rw [D.sample_eq, sub_mul, one_mul]
  exact @h (y, b * D.heightFunction y) ⟨hy, ht' b hb⟩

theorem finite_active {t : ℝ} (ht : t ≠ 0) :
    ∃ I : Finset Index, ∀ᶠ s in 𝓝 t, ∀ i ∉ I, 1 < |node i ^ 2 * s| := by
  obtain ⟨r, hr, hrt⟩ := exists_between (abs_pos.mpr ht)
  have h : {i | ¬ 1 / r ≤ |node i|}.Finite := eventually_abs_node _
  refine ⟨h.toFinset, ?_⟩
  filter_upwards [continuous_abs.continuousAt (Ioi_mem_nhds hrt)] with s hs i hi
  have hi' : 1 / r ≤ |node i| := by simpa using hi
  rw [abs_mul, abs_pow]
  calc
    1 = 1 / r * r := (div_mul_cancel₀ _ hr.ne').symm
    _ < 1 / r * |s| := mul_lt_mul_of_pos_left hs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (hi'.trans (by nlinarith [one_le_abs_node i])) (abs_nonneg _)

/-- Integrate a multilinear map on a line by expansion and moments. -/
theorem hasSum_multi {k : ℕ} (M : MultilinearMap ℝ (fun _ : Fin k => E) F)
    (v w : Fin k → E) :
    HasSum (fun i => weight i • M (node i • v + w)) (M (v + w)) := by
  have term (r : ℝ) (s : Finset (Fin k)) :
      M (s.piecewise (r • v) w) = r ^ s.card • M (s.piecewise v w) := by
    rw [← Finset.prod_const, ← M.map_piecewise_smul]
    congr 1
    funext j
    by_cases hj : j ∈ s <;> simp [hj]
  simp only [M.map_add_univ, Finset.smul_sum, term, smul_smul]
  apply hasSum_sum
  intro s _
  simpa only [one_smul] using (hasSum_moment s.card).smul_const (M (s.piecewise v w))

/-- Across the samples, integration of any fixed covariant tensor gives itself. -/
theorem Face.hasSum_pull (D : Face E) {k : ℕ} (J : E [×k]→L[ℝ] F) :
    HasSum (fun i => weight i • J.compContinuousLinearMap
      (fun _ => (D.sample (node i)).contLinear)) J := by
  let v := fun _ : Fin k => D.vertical.contLinear
  let w := fun j => ContinuousLinearMap.id ℝ E - v j
  have eq (b : ℝ) : (fun _ => (D.sample b).contLinear) = b • v + w :=
    funext fun _ => (D.sample_linear b).trans (add_comm _ _)
  have e : J.compContinuousLinearMap (v + w) = J := by
    have : v + w = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun j => add_sub_cancel (v j) _
    rw [this]
    ext
    rfl
  simp only [eq]
  conv => arg 2; rw [← e]
  let M : MultilinearMap ℝ (fun _ : Fin k => E →L[ℝ] E) (E [×k]→L[ℝ] F) :=
    (J.compContinuousLinearMapLRight (E := fun _ => E)).toMultilinearMap
  have eqM (z : Fin k → E →L[ℝ] E) : J.compContinuousLinearMap z = M z := rfl
  simp only [eqM]
  exact hasSum_multi M v w

end Yamabe.Manifolds.Seeley
end
end

/-!
# The cutoff and its jet

We give the cutoff an extra independent variable. The cut-off family has a
jointly continuous jet; all later differentiations reduce to affine pullback.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Seeley
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

def χ (r : ℝ) := Real.smoothTransition (2 * (1 - r^2))

theorem χ_zero {r} (h : 1 < |r|) : χ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs r])

theorem χ_one : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1 := by
  filter_upwards [Ioo_mem_nhds (show -(1/2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1/2 by norm_num)] with r hr
  exact Real.smoothTransition.one_of_one_le (by nlinarith [hr.1, hr.2])

variable {n : ℕ∞}

theorem χ_cd : ContDiff ℝ n χ :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

def domain (s : Set E) : Set (E × ℝ) :=
  {z | |z.2| ≤ 2 → z.1 ∈ s}

def cut (f : E → F) (z : E × ℝ) := χ z.2 • f z.1

def cutJet (f : P → E → F) (s : Set E) :=
  taylorJetWithin (fun p => cut (f p)) (s ×ˢ univ)

variable {f : P → E → F} {s : Set E} {u : Set P} {p : P} {x : E} {k : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cut_zero {g : E → F} {z : E × ℝ} (hz : 1 < |z.2|) : cut g z = 0 := by
  rw [cut, χ_zero hz, zero_smul]

omit [TopologicalSpace P] in
theorem cutJet_zero {z : E × ℝ} (hz : 1 < |z.2|) : cutJet f s p z k = 0 := by
  have he : cut (f p) =ᶠ[𝓝[s ×ˢ univ] z] fun _ => 0 := by
    filter_upwards [continuous_snd.abs.continuousWithinAt (Ioi_mem_nhds hz)] with w hw
    exact cut_zero hw
  change iteratedFDerivWithin .. = _
  rw [he.iteratedFDerivWithin_eq (cut_zero hz), iteratedFDerivWithin_fun_zero]
  rfl

lemma fst_jet (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) :
    ParametricJet n (fun p z => f p z.1)
      (fun p z k => (taylorJetWithin f s p z.1 k).compContinuousLinearMap
        fun _ => ContinuousLinearMap.fst ℝ E ℝ) u (s ×ˢ univ) :=
  (hf.jet hs).pre_affine (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
    (fun _ hz => hz.1)

theorem cutJet_face (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s)
    (hp : p ∈ u) (hx : x ∈ s) (hk : (k : ℕ∞) ≤ n) :
    cutJet f s p (x,0) k = (taylorJetWithin f s p x k).compContinuousLinearMap
      fun _ => ContinuousLinearMap.fst ℝ E ℝ := by
  have hx' : (x,(0:ℝ)) ∈ s ×ˢ univ := ⟨hx, trivial⟩
  have he : cut (f p) =ᶠ[𝓝[s ×ˢ univ] (x,0)] fun z => f p z.1 := by
    filter_upwards [continuous_snd.continuousWithinAt χ_one] with z hz
    change χ z.2 = 1 at hz
    rw [cut, hz, one_smul]
  exact ((he.iteratedFDerivWithin (𝕜 := ℝ) k).eq_of_nhdsWithin hx').trans
    ((fst_jet hf hs).eq_iterated (hs.prod uniqueDiffOn_univ) hp hx' hk).symm

lemma cut_basic (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) :
    ParametricOn n (fun p => cut (f p)) u (s ×ˢ univ) := by
  have hs' : UniqueDiffOn ℝ (s ×ˢ (univ : Set ℝ)) := hs.prod uniqueDiffOn_univ
  have ha : ContDiffOn ℝ n (fun z : E × ℝ => χ z.2) (s ×ˢ univ) :=
    (χ_cd.comp contDiff_snd).contDiffOn
  have hb : ContDiffOn ℝ n (fun z : ℝ × F => z.1 • z.2) univ :=
    (contDiff_fst.smul contDiff_snd).contDiffOn
  have hj := (ParametricJet.of_contDiffOn ha hs').prodMk (fst_jet hf hs)
  exact ((ParametricJet.of_contDiffOn hb uniqueDiffOn_univ).comp hj
    (fun _ _ => mapsTo_univ _ _)).parametric hs'

theorem cut_jet (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) :
    ParametricJet n (fun p => cut (f p)) (cutJet f s) u (domain s) := by
  apply ParametricJet.of_local
  intro z _
  by_cases hz : |z.2| < 2
  · refine ⟨s ×ˢ univ, ?_, (cut_basic hf hs).jet (hs.prod uniqueDiffOn_univ)⟩
    filter_upwards [self_mem_nhdsWithin,
      continuous_snd.abs.continuousWithinAt (Iio_mem_nhds hz)] with w hw hw'
    exact ⟨hw (le_of_lt hw'), trivial⟩
  · have hz' : 1 < |z.2| := by linarith
    exact ⟨{w | 1 < |w.2|}, continuous_snd.abs.continuousWithinAt (Ioi_mem_nhds hz'),
      ParametricJet.zero.congr (fun _ _ _ hw => cut_zero hw)
        (fun _ _ _ hw _ _ => cutJet_zero hw)⟩

/-- Bounds uniform in the cutoff variable. -/
theorem cut_bound (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s)
    (hp : p ∈ u) (hx : x ∈ s) (hk : (k : ℕ∞) ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 x,
      ∀ q ∈ u ∩ U, ∀ y ∈ s ∩ V, ∀ r ∈ Icc (-1 : ℝ) 1, ‖cutJet f s q (y,r) k‖ ≤ M := by
  apply isCompact_Icc.induction_on (p := fun T =>
    ∃ M : ℝ, 0 ≤ M ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 x,
      ∀ q ∈ u ∩ U, ∀ y ∈ s ∩ V, ∀ r ∈ T, ‖cutJet f s q (y,r) k‖ ≤ M)
  · exact ⟨0, le_rfl, univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ hr => hr.elim⟩
  · rintro _ _ h ⟨M, hM, U, hU, V, hV, hb⟩
    exact ⟨M, hM, U, hU, V, hV, fun q hq y hy r hr => hb q hq y hy r (h hr)⟩
  · rintro _ _ ⟨M, hM, U, hU, V, hV, hb⟩ ⟨M', _, U', hU', V', hV', hb'⟩
    refine ⟨max M M', le_max_of_le_left hM, U ∩ U', inter_mem hU hU', V ∩ V',
      inter_mem hV hV', ?_⟩
    rintro q ⟨hq,hq₁,hq₂⟩ y ⟨hy,hy₁,hy₂⟩ r (hr | hr)
    · exact le_max_of_le_left (hb q ⟨hq,hq₁⟩ y ⟨hy,hy₁⟩ r hr)
    · exact le_max_of_le_right (hb' q ⟨hq,hq₂⟩ y ⟨hy,hy₂⟩ r hr)
  · intro t _
    obtain ⟨M,hM⟩ := exists_gt ‖cutJet f s p (x,t) k‖
    have hc := ((cut_jet hf hs).continuousOn_coefficients k hk (p,x,t) ⟨hp,fun _ => hx⟩).norm
    obtain ⟨O,hO,hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc (Iic_mem_nhds hM))
    obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp hO
    obtain ⟨V,hV,T,hT,h'⟩ := mem_nhds_prod_iff.mp hW
    refine ⟨T, mem_nhdsWithin_of_mem_nhds hT, M, (norm_nonneg _).trans hM.le,
      U,hU,V,hV,?_⟩
    rintro q ⟨hq,hq'⟩ y ⟨hy,hy'⟩ r hr
    exact @hO' (q,y,r) ⟨h ⟨hq', h' ⟨hy',hr⟩⟩, hq, fun _ => hy⟩

end Yamabe.Manifolds.Seeley
end
end

/-!
# Extension across one face
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds.Seeley
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

namespace Face

section
variable (D : Face E)

def term (f : E → F) (i : Index) (x : E) :=
  weight i • cut f (D.lift (node i) x)

def termJet (f : P → E → F) (s : Set E) (i : Index)
    (p : P) (x : E) : FormalMultilinearSeries ℝ E F :=
  fun k => weight i •
    (cutJet f s p (D.lift (node i) x) k).compContinuousLinearMap
      (fun _ => (D.lift (node i)).contLinear)

/-- Reflection extension. -/
def reflect (f : E → F) (x : E) :=
  if 0 ≤ D.heightFunction x then f x else ∑' i, D.term f i x

def below (t : Set E) := t ∩ {x | D.heightFunction x ≤ 0}
def above (t : Set E) := t ∩ {x | 0 ≤ D.heightFunction x}

structure SampleDomain (s t : Set E) : Prop where
  above_subset : D.above t ⊆ s
  sample_mem : ∀ x ∈ D.below t, ∀ b : ℝ, b ≤ -1 → |b^2 * D.heightFunction x| ≤ 2 → D.sample b x ∈ s

end

variable {D : Face E} {s t : Set E} {u : Set P} {n : ℕ∞}
  {f : P → E → F} {p : P} {x : E} {k : ℕ}

lemma term_jet (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) (hh : D.SampleDomain s t)
    (i : Index) :
    ParametricJet n (fun p => D.term (f p) i) (D.termJet f s i) u (D.below t) := by
  have hmap : MapsTo (D.lift (node i)) (D.below t) (domain s) :=
    fun x hx h => hh.sample_mem x hx _ (node_le i) h
  exact ((cut_jet hf hs).pre_affine _ hmap).const_smul (weight i)

omit [TopologicalSpace P] in
lemma inactive {i} (hi : 1 < |node i ^ 2 * D.heightFunction x|) : D.termJet f s i p x k = 0 := by
  rw [termJet, cutJet_zero (z := D.lift (node i) x) hi]
  ext
  simp

lemma hasSum_face (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s)
    (hp : p ∈ u) (hx : x ∈ s) (hx0 : D.heightFunction x = 0) (hk : (k : ℕ∞) ≤ n) :
    HasSum (fun i => D.termJet f s i p x k) (taylorJetWithin f s p x k) := by
  have eq (i) : D.termJet f s i p x k = weight i •
      (taylorJetWithin f s p x k).compContinuousLinearMap (fun _ => (D.sample (node i)).contLinear) := by
    rw [termJet, D.lift_face _ hx0, cutJet_face hf hs hp hx hk]
    ext
    rfl
  simp only [eq]
  exact D.hasSum_pull _

lemma normal (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) (hh : D.SampleDomain s t)
    (hp : p ∈ u) (hx : x ∈ D.below t) (hk : (k : ℕ∞) ≤ n) :
    ∃ b : Index → ℝ, Summable b ∧
      ∀ᶠ z in 𝓝[u ×ˢ D.below t] (p,x), ∀ i, ‖D.termJet f s i z.1 z.2 k‖ ≤ b i := by
  by_cases hx0 : D.heightFunction x = 0
  · obtain ⟨M,hM,U,hU,V,hV,hb⟩ := cut_bound hf hs hp (hh.above_subset ⟨hx.1, hx0.ge⟩) hk
    obtain ⟨C,hC,hC'⟩ := D.lift_bound
    refine ⟨_, (summable_abs (2*k)).mul_right (M * C^k), ?_⟩
    filter_upwards [self_mem_nhdsWithin, continuous_fst.continuousWithinAt hU,
      continuous_snd.continuousWithinAt (D.locality hx0 hV)] with z hz hzU hzV i
    have hcut : ‖cutJet f s z.1 (D.lift (node i) z.2) k‖ ≤ M := by
      by_cases h : |node i ^ 2 * D.heightFunction z.2| ≤ 1
      · have h' := h.trans (show (1 : ℝ) ≤ 2 by norm_num)
        exact hb z.1 ⟨hz.1, hzU⟩ (D.sample (node i) z.2)
          ⟨hh.sample_mem _ hz.2 _ (node_le i) h', hzV _ h'⟩ _ (abs_le.mp h)
      · rw [cutJet_zero (z := D.lift (node i) z.2) (lt_of_not_ge h), norm_zero]
        exact hM
    rw [termJet, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |weight i| * (M * (|node i| ^ 2 * C)^k) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul hcut
          (pow_le_pow_left₀ (norm_nonneg _) (hC' _ (one_le_abs_node i)) k)
          (by positivity) hM
      _ = _ := by rw [mul_pow, pow_mul]; ring
  · classical
    obtain ⟨I,hI⟩ := finite_active hx0
    let b (i) := ‖D.termJet f s i p x k‖ + 1
    refine ⟨fun i => if i ∈ I then b i else 0,
      summable_of_ne_finset_zero (s := I) (fun _ hi => ite_eq_right hi), ?_⟩
    have hb : ∀ᶠ z in 𝓝[u ×ˢ D.below t] (p,x), ∀ i ∈ I, ‖D.termJet f s i z.1 z.2 k‖ ≤ b i :=
      I.eventually_all.mpr fun i _ =>
        ((term_jet hf hs hh i).continuousOn_coefficients k hk (p,x) ⟨hp,hx⟩).norm (Iic_mem_nhds (lt_add_one _))
    filter_upwards [hb, (D.heightFunction.continuous.comp continuous_snd).continuousWithinAt hI]
      with z hb' hI' i
    split
    · exact hb' i ‹_›
    · rw [inactive (hI' i ‹_›), norm_zero]

def negativeJet (D : Face E) (f : P → E → F) (s : Set E) (p : P) (x : E) :
    FormalMultilinearSeries ℝ E F := fun k => ∑' i, D.termJet f s i p x k

lemma neg_jet (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) (hh : D.SampleDomain s t)
    (hc : Convex ℝ t) :
    ParametricJet n (fun p x => ∑' i, D.term (f p) i x) (D.negativeJet f s) u (D.below t) := by
  refine ParametricJet.tsum (term_jet hf hs hh) ?_ ?_
    (fun _ hk _ hz => normal hf hs hh hz.1 hz.2 hk)
  · exact hc.inter ((convex_Iic 0).affine_preimage D.heightFunction.toAffineMap)
  · intro k hk p hp x hx
    by_cases hx0 : D.heightFunction x = 0
    · exact (hasSum_face hf hs hp (hh.above_subset ⟨hx.1, hx0.ge⟩) hx0 hk).summable
    · obtain ⟨I,hI⟩ := finite_active hx0
      exact summable_of_ne_finset_zero (s := I) fun i hi => inactive (hI.self_of_nhds i hi)

/-- Extend across one face, with an explicit germ-local formula. -/
theorem parametric_reflect (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s)
    (hh : D.SampleDomain s t)
    (hc : Convex ℝ t) (ht : UniqueDiffOn ℝ t) :
    ParametricOn n (fun p => D.reflect (f p)) u t := by
  let J p x := if 0 ≤ D.heightFunction x then taylorJetWithin f s p x else D.negativeJet f s p x
  have hpos := (hf.jet hs).mono hh.above_subset
  have hneg := neg_jet hf hs hh hc
  have agree {p} (hp : p ∈ u) {x} (hx : x ∈ t) (hx0 : D.heightFunction x = 0)
      (k : ℕ) (hk : (k : ℕ∞) ≤ n) :
      D.negativeJet f s p x k = taylorJetWithin f s p x k :=
    (hasSum_face hf hs hp (hh.above_subset ⟨hx, hx0.ge⟩) hx0 hk).tsum_eq
  refine ParametricJet.parametric (J := J) ?_ ht
  apply ParametricJet.glue (isClosed_le continuous_const D.heightFunction.continuous)
    (isClosed_le D.heightFunction.continuous continuous_const) (fun x _ => le_total 0 (D.heightFunction x))
  · exact hpos.congr (fun _ _ _ hx => ite_eq_left hx.2)
      (fun p _ x hx k _ => congrFun (show J p x = _ from ite_eq_left hx.2) k)
  · apply hneg.congr
    · intro p hp x hx
      dsimp only
      unfold reflect
      split
      next h =>
        rw [← hpos.order_zero p hp x ⟨hx.1,h⟩, ← hneg.order_zero p hp x hx,
            agree hp hx.1 (le_antisymm hx.2 h) 0 (by simp)]
      next => rfl
    · intro p hp x hx k hk
      dsimp only [J]
      split
      next h => exact (agree hp hx.1 (le_antisymm hx.2 h) k hk).symm
      next => rfl

end Face
end Yamabe.Manifolds.Seeley
end
end

end OAI
