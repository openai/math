module

public import OAI.Yamabe.Monopole.CalibrationPotential
public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.CalibrationData
public import OAI.Yamabe.Monopole.CalibrationTorsion
import Mathlib.Analysis.Calculus.ContDiff.RCLike

namespace OAI

/-!
# Local estimates at graded points

* Generic tools for patching a penalty and comparing Taylor terms.
* The orbit Hessian implies growth in normal directions.
* Bounds for the torsion term, including the sharp estimate.
-/

set_option autoImplicit false

/-!
## Local estimates: Taylor comparisons and globalization of a penalty coefficient
-/

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open Filter Topology

variable {X : Type*} [TopologicalSpace X]

private theorem patch_global (P : ℝ → X → Prop)
    (hm : ∀ p q, 1 ≤ p → p ≤ q → ∀ x, P p x → P q x)
    (hl : ∀ x, ∃ p, 1 ≤ p ∧ ∀ᶠ y in 𝓝 x, P p y)
    (hi : ∀ᶠ x in cocompact X, P 1 x) :
    ∃ p, 1 ≤ p ∧ ∀ x, P p x := by
  obtain ⟨s, hs, hout⟩ := hasBasis_cocompact.eventually_iff.mp hi
  have hc : ∃ p, 1 ≤ p ∧ ∀ x ∈ s, P p x := by
    refine hs.induction_on ⟨1, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro a b hab ⟨p, hp, h⟩
      exact ⟨p, hp, fun x hx ↦ h x (hab hx)⟩
    · rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
      refine ⟨max p q, hp.trans (le_max_left ..), ?_⟩
      rintro x (hx | hx)
      · exact hm _ _ hp (le_max_left ..) x (ha x hx)
      · exact hm _ _ hq (le_max_right ..) x (hb x hx)
    · intro x _
      obtain ⟨p, hp, h⟩ := hl x
      exact ⟨{y | P p y}, mem_nhdsWithin_of_mem_nhds h, p, hp, fun _ hy ↦ hy⟩
  obtain ⟨p, hp, h⟩ := hc
  refine ⟨p, hp, fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · exact h x hx
  · exact hm _ _ le_rfl hp x (hout hx)

private theorem exists_strict (a b d : ℝ) (hb : 0 ≤ b) (ha : b = 0 → 0 < a) :
    ∃ p : ℝ, 1 ≤ p ∧ p⁻¹*d < a + p*b := by
  rcases hb.eq_or_lt with h | h
  · have hpos := ha h.symm
    obtain ⟨p, hp⟩ := exists_gt (max 1 (d/a))
    have hm := max_lt_iff.mp hp
    exact ⟨p, hm.1.le, lt_of_lt_of_le
      ((inv_mul_lt_iff₀ (zero_lt_one.trans hm.1)).mpr ((div_lt_iff₀ hpos).mp hm.2))
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hm.1.le) hb))⟩
  · obtain ⟨p, hp⟩ := exists_gt (max 1 ((|d| - a)/b))
    have hm := max_lt_iff.mp hp
    refine ⟨p, hm.1.le, lt_of_le_of_lt ?_
      (sub_lt_iff_lt_add'.mp ((div_lt_iff₀ h).mp hm.2))⟩
    rw [inv_mul_le_iff₀ (zero_lt_one.trans hm.1)]
    exact (le_abs_self d).trans (le_mul_of_one_le_left (abs_nonneg _) hm.1.le)

/-- Suppose a continuous function `A` is positive when the penalty `B ≥ 0`
vanishes, except possibly at a locus `S`. We want to bound `A + p * B` from
below globally by a small positive multiple of `d²`. It suffices to prove
this locally near `S` (for some coefficient) and at infinity (here with
unit coefficients). -/
public theorem uniform_penalty {A B d : X → ℝ} (S : Set X)
    (ca : Continuous A) (cb : Continuous B) (cd : Continuous d) (hb : ∀ x, 0 ≤ B x)
    (hpos : ∀ x ∉ S, B x = 0 → 0 < A x)
    (hl : ∀ x ∈ S, ∃ p : ℝ, 1 ≤ p ∧ ∀ᶠ y in 𝓝 x,
      p⁻¹*(d y)^2 ≤ A y + p*B y)
    (hi : ∀ᶠ x in cocompact X, (d x)^2 ≤ A x + B x) :
    ∃ p : ℝ, 1 ≤ p ∧ ∀ x, p⁻¹*(d x)^2 ≤ A x + p*B x := by
  apply patch_global (fun p x ↦ p⁻¹*(d x)^2 ≤ A x + p*B x)
  · intro p q hp hpq x hx
    exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hp) hpq)
      (sq_nonneg _)) (le_trans hx
        (by gcongr; exact hb _))
  · intro x
    by_cases h : x ∈ S
    · exact hl x h
    obtain ⟨p, hp, hx⟩ := exists_strict _ _ ((d x)^2) (hb x) (hpos x h)
    have ht : ∀ᶠ y in 𝓝 x, p⁻¹*(d y)^2 < A y + p*B y :=
      (isOpen_lt (continuous_const.mul (cd.pow 2))
        (ca.add (continuous_const.mul cb))).mem_nhds hx
    exact ⟨p, hp, ht.mono (fun _ hy ↦ hy.le)⟩
  · simpa only [inv_one, one_mul]

/-! ### Consequences of differentiability -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {L : E →L[ℝ] F} {x : E} {ε : ℝ}

public theorem linearize_sq (hf : HasFDerivAt f L x) (he : 0 < ε) :
    ∀ᶠ v in 𝓝 0, ‖f (x+v) - f x - L v‖^2 ≤ ε * ‖v‖^2 := by
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).bound (Real.sqrt_pos.2 he)]
    with v hv
  simpa only [mul_pow, Real.sq_sqrt he.le] using pow_le_pow_left₀ (norm_nonneg _) hv 2

private theorem lower_sq (hf : HasFDerivAt f L x) (he : 0 < ε) :
    ∀ᶠ v in 𝓝 0, ‖L v‖^2 ≤ ‖f (x+v) - f x‖^2 + ε * ‖v‖^2 := by
  let δ := ε / (2*‖L‖ + 1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ * (2*‖L‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp hf).bound hd] with v hv
  rw [norm_sub_rev] at hv
  have h := (norm_sub_norm_le _ _).trans hv
  linear_combination
    2*‖L v‖*h + sq_nonneg (‖L v‖ - ‖f (x+v) - f x‖) +
    2*δ*‖v‖ * L.le_opNorm v + ‖v‖^2*hd' + δ*sq_nonneg ‖v‖

public theorem compare_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : HasFDerivAt f L x) (P : F →L[ℝ] G) (he : 0 < ε) :
    ∀ᶠ v in 𝓝 0, ‖P (L v)‖^2 ≤ ‖P (f (x+v)) - P (f x)‖^2 + ε * ‖v‖^2 :=
  lower_sq (P.hasFDerivAt.comp x hf) he

public theorem upper_linear (hf : HasFDerivAt f L x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 0, ‖f (x+v) - f x‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, h⟩ := hf.isBigO_sub.exists_pos
  have ht : Tendsto (fun v ↦ x+v) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (tendsto_id : Tendsto (fun v : E ↦ v) (𝓝 0) (𝓝 0))
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually h.bound] with v hv
  simpa using hv

end Yamabe.Monopole.Calibration.Construction
end

/-!
## Estimates based at a graded point

We prove local growth from the orbit Hessian test. We also compare the linearized
cross moments with actual moments (for the sharp torsion estimate).
-/

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open DualityComponents Spinor Filter Topology
open scoped RealInnerProductSpace

/-- Terms to penalize quadratically, complementary to the real B moment. -/
private def extra (m : DualityComponents GaugeAlgebra) : ℝ :=
  ‖partH m 0‖^2 + ‖crossPart m‖^2

private theorem extra_alt (m : DualityComponents GaugeAlgebra) :
    extra m = ‖crossPart (partB m)‖^2 + ‖partH m‖^2 := by
  rw [extra, ← parts.norm_sq_add (crossPart m), partB_crossPart, partH_crossPart,
    ← cut_norm_sq_add (partH m), add_left_comm]

private theorem extra_nonneg (m : DualityComponents GaugeAlgebra) : 0 ≤ extra m := by
  unfold extra
  positivity

private theorem penalty_eq (m : DualityComponents GaugeAlgebra) (χ : ℝ) :
    penalty m χ = extra m + χ * ‖partH m‖ := by
  rw [penalty, extra_alt]

variable {o : Spinor} {J T : GaugeAlgebra}
local notation "dμ" => ((2 : ℝ) • momentB o)

private theorem estimate_B (hm : moment o = DualityComponents.single 0 (GaugeAlgebra.partB J)) :
    ∀ᶠ ξ in 𝓝 0, ‖partB (dμ ξ) 0‖^2 ≤
      ‖partB (moment (o+ξ)) 0 - GaugeAlgebra.partB J‖^2 + ‖ξ‖^2 := by
  simpa only [ContinuousLinearMap.comp_apply, DualityComponents.proj_apply, hm, partB_single,
    GaugeAlgebra.partB_partB, single_apply, ↓reduceIte, one_mul] using
    compare_sq (hasFDerivAt_moment o) ((proj 0).comp partB) zero_lt_one

private theorem estimate_extra (hm : moment o = DualityComponents.single 0 (GaugeAlgebra.partB J)) :
    ∀ᶠ ξ in 𝓝 0, extra (dμ ξ) ≤ extra (moment (o+ξ)) + 1/256 * ‖ξ‖^2 := by
  have hp : 0 < (1/512:ℝ) := by norm_num
  have hd := hasFDerivAt_moment o
  filter_upwards [compare_sq hd ((proj 0).comp partH) hp, compare_sq hd crossPart hp]
    with ξ h₁ h₂
  simp only [ContinuousLinearMap.comp_apply, DualityComponents.proj_apply, hm, partH_single, GaugeAlgebra.partH_partB,
    map_zero, sub_zero] at h₁
  rw [hm, crossPart_single_zero, sub_zero] at h₂
  unfold extra
  linear_combination h₁ + h₂

private theorem grade_shift (hj : herm J o = o) (ξ : Spinor) :
    ⟪moment (o+ξ) 0, J⟫ - ‖o+ξ‖^2 = ⟪moment ξ 0, J⟫ - ‖ξ‖^2 := by
  rw [moment_add, DualityComponents.add_apply, DualityComponents.add_apply, DualityComponents.smul_apply, inner_add_left,
    inner_add_left, real_inner_smul_left, inner_moment_zero, inner_momentB_zero,
    hj, real_inner_self_eq_norm_sq, norm_add_sq_real]
  ring

private theorem core_grade (hj : herm J o = o) (hn : ‖GaugeAlgebra.partB J‖ = 1) (ξ : Spinor) :
    core ‖o+ξ‖ (moment (o+ξ)) J =
      2*(⟪moment ξ 0, J⟫ - ‖ξ‖^2) +
        ‖partB (moment (o+ξ)) 0 - GaugeAlgebra.partB J‖^2 := by
  rw [core, ← grade_shift hj ξ, norm_sub_sq_real, hn, real_inner_comm,
    GaugeAlgebra.parts.right_eq, inner_sub_right, partB_apply,
    GaugeAlgebra.parts.adj_left (moment (o+ξ) 0) (GaugeAlgebra.partB J), GaugeAlgebra.partB_partB]
  ring

private theorem stab_same (hs : act T o = 0) (ht : GaugeAlgebra.partH T = T)
    (ξ : Spinor) (i : Fin 3) :
    ⟪partH (moment (o+ξ)) i, T⟫ = ⟪moment ξ i, T⟫ := by
  rw [partH_apply, GaugeAlgebra.parts.adj_right, ht, moment_add, DualityComponents.add_apply,
    DualityComponents.add_apply, DualityComponents.smul_apply, inner_add_left, inner_add_left,
    real_inner_smul_left, inner_moment, inner_momentB, hs]
  simp

private theorem stab_bound (hs : act T o = 0) (ht : GaugeAlgebra.partH T = T)
    (ξ : Spinor) (χ : ℝ) (h : T = 0 ∨ χ = 1) :
    Real.sqrt (∑ i, ⟪moment ξ i, T⟫^2) ≤ χ * ‖partH (moment (o+ξ))‖ * ‖T‖ := by
  rcases h with rfl | rfl
  · simp
  rw [one_mul, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, norm_sq_eq_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← stab_same hs ht, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Quadratic growth near a graded point, in directions satisfying
the Hessian test. The coefficient can be increased since the penalty
is nonnegative; we just give one choice. -/
public theorem growth (hm : moment o = DualityComponents.single 0 (GaugeAlgebra.partB J))
    (hj : herm J o = o) (hn : ‖GaugeAlgebra.partB J‖ = 1)
    (hs : act T o = 0) (ht : GaugeAlgebra.partH T = T) :
    ∀ᶠ ξ in 𝓝 0,
      3*‖ξ‖^2 ≤
        2*(⟪moment ξ 0, J⟫ - ‖ξ‖^2) +
        ‖partB (dμ ξ) 0‖^2 +
        256*(‖partH (dμ ξ) 0‖^2 + ‖crossPart (dμ ξ)‖^2) +
        8*Real.sqrt (∑ i, ⟪moment ξ i, T⟫^2) →
      ∀ χ : ℝ, 0 ≤ χ → (T = 0 ∨ χ = 1) →
        ‖ξ‖^2 ≤ core ‖o+ξ‖ (moment (o+ξ)) J +
          (256 + 8 * ‖T‖) * penalty (moment (o+ξ)) χ := by
  filter_upwards [estimate_B hm, estimate_extra hm] with ξ hb he
  intro hh χ hχ h
  rw [← extra] at hh
  rw [core_grade hj hn, penalty_eq]
  linear_combination hh + hb + 256*he + 8*stab_bound hs ht ξ χ h +
    8*‖T‖ * extra_nonneg (moment (o+ξ)) +
    256*‖partH (moment (o+ξ))‖ * hχ

/-- The linearized cross-moment comparison used in the sharp estimate. -/
public theorem compare_cross (hm : moment o = DualityComponents.single 0 (GaugeAlgebra.partB J))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ξ in 𝓝 0,
      1.1*‖partB (crossPart (dμ ξ))‖^2 + 300*‖partH (crossPart (dμ ξ))‖^2 ≤
        1.1*‖crossPart (partB (moment (o+ξ)))‖^2 + 300*‖partH (moment (o+ξ))‖^2 +
          ε*‖ξ‖^2 := by
  have hp : 0 < ε/301.1 := by positivity
  have hd := hasFDerivAt_moment o
  filter_upwards [compare_sq hd (partB.comp crossPart) hp,
    compare_sq hd (partH.comp crossPart) hp] with ξ hb hh
  simp only [ContinuousLinearMap.comp_apply, hm, crossPart_single_zero, map_zero,
    sub_zero] at hb hh
  rw [partB_crossPart (moment (o+ξ))] at hb
  rw [partH_crossPart (moment (o+ξ))] at hh
  have hc := pow_le_pow_left₀ (norm_nonneg _)
    (cuts.norm_right_le (partH (moment (o+ξ)))) 2
  linear_combination 1.1*hb + 300*hh + 300*hc

end Yamabe.Monopole.Calibration.Construction
end

/-!
## Paying for the torsion term out of kinetic and potential energy

These inequalities do not involve the gauge representation.
-/

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open Complex (I)

variable {V : Type*} {h A : ℝ}

/-- The negative calibration torsion term. -/
@[expose] public def bias (h : ℝ) (N : WedgeCoefficients) (σ : V → ℂ) (w : Fin 4 → V) : ℝ :=
  -(2*h * (∑ i, N i * σ (w i)).re)

public theorem bias_split (h : ℝ) (N : WedgeCoefficients) (σ σ₀ : V → ℂ) (w : Fin 4 → V) :
    bias h N σ w = bias h N σ₀ w + bias h N (fun x ↦ σ x - σ₀ x) w := by
  simp only [bias, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  ring

variable [NormedAddCommGroup V] {σ : V → ℂ}

private theorem term_le (hσ : ∀ x, ‖σ x‖ ≤ A * ‖x‖) (a : ℂ) (x : V) :
    -(a * σ x).re ≤ ‖a‖ * (A * ‖x‖) := by
  calc
    _ ≤ |(a * σ x).re| := neg_le_abs _
    _ ≤ ‖a * σ x‖ := Complex.abs_re_le_norm _
    _ = ‖a‖ * ‖σ x‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hσ x) (norm_nonneg _)

/-- General estimate, charging potential proportional to squared norm of torsion. -/
public theorem bias_bound [NormedSpace ℂ V] (hh : 1 ≤ h)
    (hσ : ∀ x, ‖σ x‖ ≤ A * ‖x‖) (N : WedgeCoefficients) (w : Fin 4 → V) :
    bias h N σ w ≤ kinetic h w / 32 + 16*h^2*‖N‖^2*A^2 := by
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  calc
    bias h N σ w = ∑ i, -(2*h)*(N i * σ (w i)).re := by
      rw [bias, ← Finset.mul_sum, ← Complex.re_sum, neg_mul]
    _ ≤ ∑ i, ((1/16:ℝ)*‖w i‖^2 + 16*h^2*A^2*‖N i‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      linear_combination 2*h * term_le hσ (N i) (w i)
        + sq_nonneg (‖w i‖ / 4 - 4*h*‖N i‖*A)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← EuclideanSpace.norm_sq_eq]
      linear_combination kinetic_lower hh w / 32

variable [InnerProductSpace ℂ V]

/-- Split two entries into P and Q. -/
private theorem pair_eq (hadd : ∀ x y, σ (x+y) = σ x + σ y)
    (hi : ∀ x, σ (I • x) = I * σ x) (a b : ℂ) (x y : V) :
    2 * (a * σ x + b * σ y) =
      (a + I*b)*σ (x - I • y) + (a - I*b)*σ (x + I • y) := by
  have : σ (x - I • y) = σ x - σ (I • y) := by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  rw [this, hadd, hi]
  linear_combination 2*b*σ y * Complex.I_sq

private theorem pair_le (hh : 1 ≤ h)
    (hσ : ∀ x, ‖σ x‖ ≤ A * ‖x‖)
    (hadd : ∀ x y, σ (x+y) = σ x + σ y)
    (hi : ∀ x, σ (I • x) = I * σ x)
    (a b : ℂ) (x y : V) :
    -(2*h * (a * σ x + b * σ y).re) ≤
      (15/16)*(2*(‖x‖^2 + ‖y‖^2) + (2*h - 2)*‖x + I • y‖^2) +
      4/15 * h*A^2*(h*‖a + I*b‖^2 + ‖a - I*b‖^2) := by
  -- Budget 15/16 of |P|² + h |Q|² for two Young inequalities
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  have e := congrArg Complex.re (pair_eq hadd hi a b x y)
  rw [two_mul, Complex.add_re, ← two_mul] at e
  rw [Complex.add_re ((a + I*b)*_)] at e
  have par := parallelogram_law_with_norm ℂ x (I • y)
  rw [norm_smul, Complex.norm_I, one_mul] at par
  linear_combination
    h * term_le hσ (a + I*b) (x - I • y) +
    h * term_le hσ (a - I*b) (x + I • y) - h*e +
    15/16 * sq_nonneg (‖x - I • y‖ - 8/15*h*A*‖a + I*b‖) +
    15/16*h * sq_nonneg (‖x + I • y‖ - 8/15*A*‖a - I*b‖) +
    15/16 * par + 15/16 * ‖x + I • y‖^2 * hh

private theorem cost_le (hh : 0 ≤ h) {N : WedgeCoefficients} (hN : Ramp h N) :
    h*(‖N 0 + I*N 1‖^2 + ‖N 2 + I*N 3‖^2) +
      ‖N 0 - I*N 1‖^2 + ‖N 2 - I*N 3‖^2 ≤ (45/16)*h := by
  -- 4·.8² + 1/4 = 2.81 < 45/16
  have hs : short N ^ 2 ≤ (0.8:ℝ)^2 := pow_le_pow_left₀ (short_nonneg _) hN.1 _
  rw [short_sq] at hs
  linear_combination 4*h*hs + 4*split_short N + 2*hN.2 +
    4*sq_nonneg (short N) + hh/400

/-- Under the ramp condition, a complex-linear form of norm ≤ A can be
paid for at a cost of (3/4) h² A² together with 15/16 of the kinetic energy. -/
public theorem bias_sharp (hh : 1 ≤ h) {N : WedgeCoefficients} (hN : Ramp h N)
    (hσ : ∀ x, ‖σ x‖ ≤ A * ‖x‖)
    (hadd : ∀ x y, σ (x+y) = σ x + σ y)
    (hi : ∀ x, σ (I • x) = I * σ x)
    (w : Fin 4 → V) :
    bias h N σ w ≤ 15/16 * kinetic h w + 3/4*h^2*A^2 := by
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  rw [bias, Fin.sum_univ_four, add_assoc (_+_), Complex.add_re, kinetic, Fin.sum_univ_four]
  linear_combination
    pair_le hh hσ hadd hi (N 0) (N 1) (w 0) (w 1) +
    pair_le hh hσ hadd hi (N 2) (N 3) (w 2) (w 3) +
    4/15*h*A^2 * cost_le hh₀ hN

end Yamabe.Monopole.Calibration.Construction
end

/-!
## Adjusted symplectic potential and the sharp torsion bound
-/

noncomputable section
namespace Yamabe.Monopole.Calibration.Construction
open DualityComponents Filter Topology
open Complex (I)
open scoped ComplexConjugate ContDiff

/-- Auxiliary for working with `Coefficients.adjustedPotential` before assembling a kit. -/
@[expose] public def adjusted (φ : Spinor → ℂ) (v : Spinor) : Spinor →L[ℝ] ℂ :=
  omegaR v - fderiv ℝ φ v

variable {φ : Spinor → ℂ}

public theorem adjusted_smooth (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (adjusted φ) :=
  omegaR.contDiff.sub (hφ.fderiv_right (by simp))

public theorem adjusted_lip (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C, LipschitzWith C (adjusted φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hc.fderiv ℝ) hd (by simp)
  exact ⟨_, omegaR.lipschitzWith.sub hC⟩

public theorem adjusted_zero {x : Spinor}
    (h : ∀ u, fderiv ℝ φ x u = Spinor.omega x u) :
    adjusted φ x = 0 :=
  sub_eq_zero.mpr (ContinuousLinearMap.ext (fun u ↦ (h u).symm))

public theorem adjusted_equivariant (hφ : ContDiff ℝ ∞ φ)
    (A : Spinor →L[ℝ] Spinor) (B : ℂ →L[ℝ] ℂ)
    (he : ∀ x, φ (A x) = B (φ x))
    (ho : ∀ x u, Spinor.omega (A x) (A u) = B (Spinor.omega x u))
    (v u : Spinor) :
    adjusted φ (A v) (A u) = B (adjusted φ v u) := by
  have hd := hφ.differentiable (by simp)
  have dl := (hd (A v)).hasFDerivAt.comp v A.hasFDerivAt
  have dr := B.hasFDerivAt.comp v (hd v).hasFDerivAt
  rw [show φ ∘ A = B ∘ φ from funext he] at dl
  have eq : fderiv ℝ φ (A v) (A u) = B (fderiv ℝ φ v u) :=
    DFunLike.congr_fun (dl.unique dr) u
  simp only [adjusted, _root_.sub_apply, omegaR_apply, ho, eq, map_sub]

public theorem adjusted_phase (hφ : ContDiff ℝ ∞ φ) (z : ℂ)
    (he : ∀ x, φ (z • x) = z^2 * φ x)
    (v u : Spinor) :
    adjusted φ (z • v) (z • u) = z^2 * adjusted φ v u :=
  adjusted_equivariant hφ (ContinuousLinearMap.lsmul ℝ ℂ z)
    (ContinuousLinearMap.lsmul ℝ ℂ (z^2)) he (fun x y ↦ by
      simp only [ContinuousLinearMap.lsmul_apply, map_smul,
        _root_.smul_apply, ← mul_smul, sq]) v u

public theorem adjusted_j (hφ : ContDiff ℝ ∞ φ)
    (he : ∀ x, φ (Spinor.j x) = conj (φ x))
    (v u : Spinor) :
    adjusted φ (Spinor.j v) (Spinor.j u) = conj (adjusted φ v u) :=
  adjusted_equivariant hφ Spinor.j Complex.conjCLE.toContinuousLinearMap
    he Spinor.omega_j_j v u

private theorem adjusted_deriv (hφ : ContDiff ℝ ∞ φ)
    {o : Spinor} {A : Spinor →L[ℝ] Spinor}
    (hd : ∀ ξ u, fderiv ℝ (fderiv ℝ φ) o ξ u = Spinor.omega (ξ - A ξ) u) :
    HasFDerivAt (adjusted φ) (omegaR.comp A) o := by
  have he : omegaR.comp A = omegaR - fderiv ℝ (fderiv ℝ φ) o := by
    refine ContinuousLinearMap.ext fun ξ ↦ ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
      omegaR_apply, hd, map_sub, sub_sub_cancel]
  rw [he]
  have hc : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact omegaR.hasFDerivAt.sub (hc.differentiable (by simp) o).hasFDerivAt

/-! ### Sharp estimate -/

variable {h L : ℝ} {N : WedgeCoefficients}

private theorem bias_vs (hh : 1 ≤ h) (hN : Ramp h N)
    (S : Spinor →L[ℝ] ℂ) (a : Spinor) (w : Fin 4 → Spinor) :
    bias h N S w ≤ 31/32 * kinetic h w +
      3/4*h^2*‖a‖^2 + 16*h^2*‖N‖^2*‖S - omegaR a‖^2 := by
  rw [bias_split _ _ _ (Spinor.omega a)]
  have hb : ∀ x, ‖S x - Spinor.omega a x‖ ≤ ‖S - omegaR a‖ * ‖x‖ :=
    (S - omegaR a).le_opNorm
  have h₁ := bias_sharp (σ := Spinor.omega a) hh hN (Spinor.norm_omega_le a)
    (map_add _) (fun x ↦ (Spinor.omega a).map_smul I x) w
  have h₂ := bias_bound (σ := fun x ↦ S x - Spinor.omega a x) hh hb N w
  linear_combination h₁ + h₂

private theorem scale_le (hh : 1 ≤ h) (hL : h ≤ L) (hN : Ramp h N) :
    3/4*h^2 + 16*h^2*‖N‖^2 ≤ 3/4*L^2 + 2*L^3 := by
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  linear_combination
    16*h^2 * hN.2 + 3/4 * pow_le_pow_left₀ hh₀ hL 2 +
    2 * pow_le_pow_left₀ hh₀ hL 3

private theorem spend (hh : 1 ≤ h) (hL : h ≤ L) (hN : Ramp h N)
    {S : Spinor →L[ℝ] ℂ} {a : Spinor} {m : DualityComponents GaugeAlgebra}
    {ε Δ : ℝ} (hΔ : (3/4*L^2 + 2*L^3)*ε ≤ Δ)
    (herr : ‖S - omegaR a‖^2 ≤ ε)
    (ha : ‖a‖^2 ≤ 1.1*‖crossPart (partB m)‖^2 + 300*‖partH m‖^2 + ε)
    (w : Fin 4 → Spinor) :
    bias h N S w ≤ 31/32 * kinetic h w + reserve h m + Δ := by
  have hε : 0 ≤ ε := (sq_nonneg _).trans herr
  unfold reserve
  linear_combination
    bias_vs hh hN S a w + 16*h^2*‖N‖^2 * herr +
    3/4*h^2 * ha + ε * scale_le hh hL hN + hΔ +
    0.075*h^2 * sq_nonneg ‖crossPart (partB m)‖ +
    75*h^2 * sq_nonneg ‖partH m‖

variable {o : Spinor}
local notation "dμ" => ((2 : ℝ) • Spinor.momentB o)

/-- Near a graded point, if τ vanishes there and its linearization
has the cross-moment bound, then paying the reserve leaves arbitrarily
small loss relative to square distance. -/
public theorem sharp_cost {J : GaugeAlgebra}
    (hm : Spinor.moment o = DualityComponents.single 0 (GaugeAlgebra.partB J))
    (hφ : ContDiff ℝ ∞ φ) (hz : adjusted φ o = 0)
    (A : Spinor →L[ℝ] Spinor)
    (hd : ∀ ξ u, fderiv ℝ (fderiv ℝ φ) o ξ u = Spinor.omega (ξ - A ξ) u)
    (ha : ∀ ξ, ‖A ξ‖^2 ≤ 1.1*‖partB (crossPart (dμ ξ))‖^2 +
                            300*‖partH (crossPart (dμ ξ))‖^2)
    (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ξ in 𝓝 0, ∀ h, 1 ≤ h → h ≤ L → ∀ N, Ramp h N → ∀ w : Fin 4 → Spinor,
      bias h N (adjusted φ (o+ξ)) w ≤
        31/32 * kinetic h w + reserve h (Spinor.moment (o+ξ)) + δ*‖ξ‖^2 := by
  have he : 0 < δ / (3/4*L^2 + 2*L^3) := by positivity
  filter_upwards [linearize_sq (adjusted_deriv hφ hd) he, compare_cross hm he] with ξ herr hm'
  rw [hz, sub_zero, ContinuousLinearMap.comp_apply] at herr
  intro h hh hl N hN w
  refine spend hh hl hN ?_ herr ((ha ξ).trans hm') w
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

end Yamabe.Monopole.Calibration.Construction
end

/-! ## A crude estimate for the secondary formula -/

namespace Yamabe.Monopole.Calibration.Construction

open DualityComponents Spinor Filter
open Complex (I)

private theorem theta_lower {C T : ℝ} (hc : 0 ≤ C)
    {v : Spinor} {F : DualityComponents GaugeAlgebra} {θ : Spinor →L[ℝ] ℝ}
    (hF : ‖F‖ ≤ C * (1 + ‖v‖^2)) (hθ : ‖θ‖ ≤ T) :
    -θ (act (F 0) v - I • v) ≤ T * (‖act‖ * C + 1) * (1 + ‖v‖^2)^2 := by
  have hx : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith only [sq_nonneg (‖v‖ - 1/2)]
  have h1 : 1 ≤ 1 + ‖v‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have h : ‖act (F 0) v - I • v‖ ≤ (‖act‖ * C + 1) * (1 + ‖v‖^2)^2 := by
    rw [add_mul, one_mul, sq (1 + _), ← mul_assoc (_ * C), mul_assoc ‖act‖ C]
    refine (norm_sub_le _ _).trans (add_le_add ((act.le_opNorm₂ ..).trans ?_) ?_)
    · gcongr
      exact (norm_apply_le F _).trans hF
    · rw [norm_smul, Complex.norm_I]
      gcongr
  have ht := (norm_nonneg _).trans hθ
  rw [mul_assoc T]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (θ.le_opNorm _).trans (mul_le_mul hθ h (norm_nonneg _) ht)

private theorem relative_sq {x d r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hd : r ≤ d)
    (h : x ≤ d + 1) :
    1 + x^2 ≤ (2 + 3/r^2) * d^2 := by
  have he : (3/r^2)*r^2 = (3:ℝ) := div_mul_cancel₀ _ (by positivity)
  linear_combination pow_le_pow_left₀ hx h 2 + sq_nonneg (d-1) +
    (3/r^2) * pow_le_pow_left₀ hr.le hd 2 - he

/-- Away from the unit orbit, the secondary estimate holds for trivial
growth reasons. -/
public theorem secondary_far {C T r : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ T) (hr : 0 < r) :
    ∀ᶠ K : ℝ in atTop, ∀ {d : ℝ} {v : Spinor} {F : DualityComponents GaugeAlgebra} {θ : Spinor →L[ℝ] ℝ},
      ‖F‖ ≤ C * (1 + ‖v‖^2) → ‖θ‖ ≤ T → r ≤ d → ‖v‖ ≤ d + 1 →
      ‖partH F‖^2 ≤ 2 + 2 * θ (act (F 0) v - I • v) + K * (1 + ‖v‖^2) * d^2 := by
  filter_upwards [eventually_ge_atTop
      ((C^2 + 2*T*(‖act‖*C + 1)) * (2 + 3/r^2))] with K hK
  intro d v F θ hF hθ hd hx
  have hn := pow_le_pow_left₀ (norm_nonneg _) ((parts.norm_right_le F).trans hF) 2
  linear_combination hn + 2 * theta_lower hc hF hθ +
    (C^2 + 2*T*(‖act‖*C + 1)) * (1 + ‖v‖^2) *
      relative_sq (norm_nonneg _) hr hd hx +
    (1 + ‖v‖^2) * d^2 * hK

end Yamabe.Monopole.Calibration.Construction

end OAI
