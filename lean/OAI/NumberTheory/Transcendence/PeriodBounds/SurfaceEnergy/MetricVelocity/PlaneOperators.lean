module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity
import OAI.NumberTheory.Transcendence.Arcs.Surface.HodgeEnergy
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Plane operator calculations for Dirichlet energy

Reuses Arcs.Surface.Hodge.Energy for its planar linear algebra.

Here composition can be written as multiplication in the ℝ-algebra
of endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Op
variable {g : Op}

theorem det_mul (g h : Op) : (g * h).det = g.det * h.det :=
  LinearMap.det_comp g.toLinearMap h.toLinearMap

theorem det_comp (g h : Op) : (g.comp h).det = g.det * h.det :=
  det_mul g h

theorem det_one : (1 : Op).det = 1 :=
  LinearMap.det_id

-- Also Complex.finrank_real_complex (not imported here)
private theorem finrank : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]

-- Also in MetricMesh.Standards (det_scaled); routine wrapper to avoid extra imports.
theorem det_smul (g : Op) (c : ℝ) : (c • g).det = c ^ 2 * g.det := by
  change LinearMap.det (c • g.toLinearMap) = _
  rw [LinearMap.det_smul, finrank]

theorem det_adjoint (g : Op) : g.adjoint.det = g.det := by
  let b := Complex.orthonormalBasisOneI
  change LinearMap.det _ = LinearMap.det _
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    ← adjoint_toLinearMap, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
    star_trivial]

theorem det_zero : (0 : Op).det = 0 := by
  change LinearMap.det (0 : Module.End ℝ ℂ) = 0
  simp [finrank]

theorem isInvertible (h : g.det ≠ 0) : g.IsInvertible := by
  exact ⟨(g.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv, rfl⟩

theorem inverse_mul_self (h : g.det ≠ 0) : g.inverse * g = 1 :=
  (isInvertible h).inverse_comp_self

theorem mul_inverse_self (h : g.det ≠ 0) : g * g.inverse = 1 :=
  (isInvertible h).self_comp_inverse

theorem det_ne_zero (h : g.IsInvertible) : g.det ≠ 0 := by
  have hg : g * g.inverse = 1 := h.self_comp_inverse
  intro h
  apply zero_ne_one (α := ℝ)
  rw [← det_one, ← hg, det_mul, h, zero_mul]

theorem inverse_eq_zero (h : g.det = 0) : g.inverse = 0 :=
  inverse_of_not_isInvertible fun hg => det_ne_zero hg h

theorem det_inverse (g : Op) : g.inverse.det = g.det⁻¹ := by
  by_cases h : g.det = 0
  · rw [inverse_eq_zero h, h, det_zero, inv_zero]
  exact eq_inv_of_mul_eq_one_left (by rw [← det_mul, inverse_mul_self h, det_one])

theorem norm_pos (h : g.det ≠ 0) : 0 < ‖g‖ := by
  refine norm_pos_iff.mpr ?_
  rintro rfl
  exact h det_zero

theorem inverse_one : (1 : Op).inverse = 1 :=
  ContinuousLinearMap.inverse_id

/-! ## Distortion -/

open Arcs.Surface.Plane

/-- Adapted from `Arcs.Surface.Hodge.Wedge`, det_le. -/
theorem abs_det_le (g : Op) : |g.det| ≤ ‖g‖ ^ 2 := by
  rw [Arcs.Surface.Plane.det, norm_op, abs_le]
  constructor <;> nlinarith [mul_nonneg (norm_nonneg (plus g)) (norm_nonneg (minus g))]

theorem det_mul_norm_le (g : Op) (x : ℂ) :
    |g.det| * ‖x‖ ≤ ‖g‖ * ‖g x‖ := by
  rw [Arcs.Surface.Plane.det, sq_sub_sq, ← norm_op, abs_mul, abs_norm,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [split g]
  simpa only [norm_neg, norm_mul, Complex.norm_conj, sub_neg_eq_add,
    ← sub_mul, abs_mul, abs_norm] using
    abs_norm_sub_norm_le (plus g * x) (-(minus g * (starRingEnd ℂ) x))

private theorem norm_inverse_le (h : g.det ≠ 0) :
    ‖g.inverse‖ ≤ ‖g‖ / |g.det| := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  simpa only [(isInvertible h).self_apply_inverse] using det_mul_norm_le g (g.inverse x)

theorem norm_inverse (g : Op) :
    ‖g.inverse‖ = ‖g‖ / |g.det| := by
  by_cases h : g.det = 0
  · rw [inverse_eq_zero h, norm_zero, h, abs_zero, div_zero]
  refine le_antisymm (norm_inverse_le h) ?_
  rw [div_le_iff₀ (abs_pos.mpr h)]
  simpa only [(isInvertible h).inverse_inverse, det_inverse, abs_inv, div_inv_eq_mul] using
    norm_inverse_le (det_ne_zero (isInvertible h).inverse)

theorem distortion (h : 0 < g.det) :
    ‖g‖ ^ 2 / g.det = ‖g‖ * ‖g.inverse‖ := by
  rw [norm_inverse, abs_of_pos h, ← mul_div_assoc, sq]

theorem ellipticity (h : 0 < g.det) {K : ℝ} (hK : 0 ≤ K) :
    ‖g‖ ^ 2 ≤ K * g.det ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ, c * ‖v‖ ≤ ‖g v‖ ∧ ‖g v‖ ≤ K * c * ‖v‖ := by
  have hg := isInvertible h.ne'
  have hc := norm_pos (det_ne_zero hg.inverse)
  rw [← div_le_iff₀ h, distortion h]
  constructor
  · intro hK'
    refine ⟨‖g.inverse‖⁻¹, inv_pos.mpr hc, fun v => ⟨?_, ?_⟩⟩
    · rw [inv_mul_le_iff₀ hc]
      simpa only [hg.inverse_apply_self] using g.inverse.le_opNorm (g v)
    · have : ‖g‖ ≤ K * ‖g.inverse‖⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hc]
      exact (g.le_opNorm v).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  · rintro ⟨c, hc', H⟩
    have h₁ : ‖g‖ ≤ K * c := g.opNorm_le_bound (by positivity) (fun x => (H x).2)
    have h₂ : ‖g.inverse‖ ≤ c⁻¹ := by
      refine g.inverse.opNorm_le_bound (by positivity) fun x => ?_
      rw [le_inv_mul_iff₀ hc']
      simpa only [hg.self_apply_inverse] using (H (g.inverse x)).1
    exact (mul_le_mul h₁ h₂ hc.le (by positivity)).trans
      (mul_inv_cancel_right₀ hc'.ne' K).le

/-! ## Gram and positive operators -/

theorem inverse_mul (g h : Op) : (g * h).inverse = h.inverse * g.inverse := by
  by_cases hh : h.det = 0
  · rw [inverse_eq_zero hh, zero_mul]
    exact inverse_eq_zero (by rw [det_mul, hh, mul_zero])
  exact (isInvertible hh).inverse_comp_of_right

theorem inverse_adjoint (g : Op) : g.adjoint.inverse = g.inverse.adjoint := by
  rw [← ringInverse_eq_inverse]
  exact Ring.inverse_star g

theorem adjoint_mul (g h : Op) : (g * h).adjoint = h.adjoint * g.adjoint :=
  adjoint_comp _ _

theorem det_gram (g : Op) : (g.adjoint * g).det = g.det ^ 2 := by
  rw [det_mul, det_adjoint, sq]

theorem det_nonneg (hg : g.IsPositive) : 0 ≤ g.det := by
  change 0 ≤ LinearMap.det g.toLinearMap
  rw [hg.isSymmetric.det_eq_prod_eigenvalues finrank]
  exact Finset.prod_nonneg fun i _ => hg.toLinearMap.nonneg_eigenvalues _ i

theorem det_ne_zero_iff_injective :
    g.det ≠ 0 ↔ Function.Injective g :=
  ⟨fun h => (isInvertible h).injective, fun h => by
    change LinearMap.det g.toLinearMap ≠ 0
    rwa [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]⟩

theorem isPositive_gram (g : Op) : (g.adjoint * g).IsPositive :=
  isPositive_adjoint_comp_self g

abbrev tr (g : Op) := LinearMap.trace ℝ ℂ g.toLinearMap

theorem tr_mul_cycle (f g h : Op) :
    tr (f * g * h) = tr (h * f * g) :=
  LinearMap.trace_mul_cycle _ f.toLinearMap g.toLinearMap h.toLinearMap

theorem tr_eq (g : Op) :
    tr g = quad g 1 + quad g Complex.I := by
  rw [tr, LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI, Fin.sum_univ_two,
    Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)

theorem sqrt_det_le (hg : g.IsPositive) :
    √g.det ≤ tr g / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg hg.toLinearMap.trace_nonneg (by norm_num), ?_⟩
  change LinearMap.det _ ≤ _
  rw [hg.isSymmetric.det_eq_prod_eigenvalues finrank, Fin.prod_univ_two, tr,
    hg.isSymmetric.trace_eq_sum_eigenvalues finrank, Fin.sum_univ_two]
  have h (a b : ℝ) : a * b ≤ ((a + b) / 2)^2 := by nlinarith [sq_nonneg (a - b)]
  exact h _ _

theorem ext {p q : Op} (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (h : ∀ v, quad p v = quad q v) : p = q := by
  apply coe_injective
  rw [← sub_eq_zero, ← (hp.sub hq).inner_map_self_eq_zero]
  intro x
  rw [LinearMap.sub_apply, inner_sub_left]
  exact sub_eq_zero.mpr (h x)

end Op

variable {g h e q : Op}

theorem quad_smul (q : Op) (a : ℝ) (x : ℂ) :
    quad (a • q) x = a * quad q x := by
  rw [quad, smul_apply, real_inner_smul_left, quad]

theorem quad_zero (x : ℂ) : quad 0 x = 0 := by simp [quad]

theorem quad_add (p q : Op) (x : ℂ) :
    quad (p + q) x = quad p x + quad q x := by
  simp [quad, inner_add_left]

theorem quad_nonneg (hq : q.IsPositive) (x : ℂ) : 0 ≤ quad q x :=
  hq.re_inner_nonneg_left x

theorem quad_one (x : ℂ) : quad 1 x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

theorem quad_comp (q e : Op) (x : ℂ) :
    quad (e.adjoint * q * e) x = quad q (e x) :=
  e.adjoint_inner_left _ _

theorem quad_adjoint_comp_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (l : ℂ →L[ℝ] E) (x : ℂ) :
    quad (l.adjoint.comp l) x = ‖l x‖ ^ 2 :=
  (l.adjoint_inner_left _ _).trans (real_inner_self_eq_norm_sq _)

theorem quad_gram (g : Op) (x : ℂ) :
    quad (g.adjoint * g) x = ‖g x‖ ^ 2 :=
  quad_adjoint_comp_self _ _

theorem abs_quad_le (q : Op) (x : ℂ) :
    |quad q x| ≤ ‖q‖ * ‖x‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (q.le_opNorm x) (norm_nonneg _))

theorem Op.norm_le_of_quad_le (hq : q.IsPositive) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : ℂ, quad q x ≤ K * ‖x‖ ^ 2) : ‖q‖ ≤ K := by
  rw [norm_eq_iSup_rayleighQuotient q hq.isSymmetric]
  apply ciSup_le
  intro x
  change |quad q x / ‖x‖ ^ 2| ≤ K
  rw [abs_of_nonneg (div_nonneg (quad_nonneg hq x) (sq_nonneg _))]
  exact div_le_of_le_mul₀ (sq_nonneg _) hK (h x)

theorem Op.gram_eq (hs : ∀ x : ℂ, ‖g x‖ = ‖h x‖) :
    g.adjoint * g = h.adjoint * h := by
  refine Op.ext (Op.isPositive_gram g).isSymmetric (Op.isPositive_gram h).isSymmetric fun v => ?_
  rw [quad_gram, quad_gram, hs]

theorem Op.abs_det_eq (hs : ∀ x : ℂ, ‖g x‖ = ‖h x‖) :
    |g.det| = |h.det| := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Op.det_gram, ← Op.det_gram, Op.gram_eq hs]

theorem Op.isPositive_conj (hq : q.IsPositive) (e : Op) :
    (e.adjoint * q * e).IsPositive :=
  hq.adjoint_conj e

theorem Op.apply_eq_zero (hq : q.IsPositive) {v : ℂ} (hv : quad q v = 0) :
    q v = 0 := by
  obtain ⟨m, u, rfl⟩ := isPositive_iff_eq_sum_rankOne.mp hq
  simp only [quad, sum_apply, InnerProductSpace.rankOne_apply, sum_inner,
    real_inner_smul_left, ← sq] at hv
  rw [sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv i hi
  rw [InnerProductSpace.rankOne_apply, sq_eq_zero_iff.mp hh, zero_smul]

theorem Op.det_eq_zero (hq : q.IsPositive) {v : ℂ} (hv : v ≠ 0) (hh : quad q v = 0) :
    q.det = 0 := by
  by_contra h
  exact hv ((Op.isInvertible h).injective ((Op.apply_eq_zero hq hh).trans (map_zero q).symm))

theorem Op.det_conj (q e : Op) :
    (e.adjoint * q * e).det = q.det * e.det ^ 2 := by
  rw [Op.det_mul, Op.det_mul, Op.det_adjoint]
  ring

theorem Op.sqrt_det_conj (q e : Op) :
    √((e.adjoint * q * e).det) = √(q.det) * |e.det| := by
  rw [Op.det_conj, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem Op.sqrt_det_smul (q : Op) {a : ℝ} (ha : 0 ≤ a) :
    √((a • q).det) = a * √(q.det) := by
  rw [Op.det_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-! ## Density -/

theorem dens_nonneg (g : Op) (hq : q.IsPositive) : 0 ≤ dens g q :=
  mul_nonneg (div_nonneg (add_nonneg (quad_nonneg hq _) (quad_nonneg hq _)) (by norm_num))
    (abs_nonneg _)

theorem dens_zero (g : Op) : dens g 0 = 0 := by
  simp [dens, quad_zero]

theorem dens_smul (g q : Op) (a : ℝ) :
    dens g (a • q) = a * dens g q := by
  unfold dens
  rw [quad_smul, quad_smul, ← mul_add, mul_div_assoc, mul_assoc]

theorem dens_one (q : Op) : dens 1 q = Op.tr q / 2 := by
  rw [dens, Op.inverse_one, Op.det_one, abs_one, mul_one, Op.tr_eq]
  rfl

theorem dens_mul (g q e : Op) :
    dens (g * e) (e.adjoint * q * e) = dens g q * |e.det| := by
  unfold dens
  rw [Op.det_mul, abs_mul, ← mul_assoc]
  by_cases he : e.det = 0
  · rw [he, abs_zero, mul_zero, mul_zero]
  have hen := (Op.isInvertible he).self_apply_inverse
  simp only [quad_comp, Op.inverse_mul, mul_apply_eq_comp, hen]

theorem dens_tr (g q : Op) :
    dens g q = Op.tr (g.inverse.adjoint * q * g.inverse) / 2 * |g.det| := by
  rw [dens, Op.tr_eq, quad_comp, quad_comp]

theorem dens_gram (g q : Op) :
    dens g q =
      Op.tr ((g.adjoint * g).inverse * q) / 2 * √((g.adjoint * g).det) := by
  rw [dens_tr, Op.tr_mul_cycle, Op.inverse_mul, Op.inverse_adjoint,
    Op.det_gram, Real.sqrt_sq_eq_abs]

theorem dens_congr (q : Op) (hs : ∀ v : ℂ, ‖g v‖ = ‖h v‖) :
    dens g q = dens h q := by
  rw [dens_gram, dens_gram, Op.gram_eq hs]

theorem dens_smul_left (g q : Op) {a : ℝ} (ha : a ≠ 0) :
    dens (a • g) q = dens g q := by
  have h := dens_mul g q (a • 1)
  have hg (w : Op) : w * (a • 1) = a • w := by
    simpa only [mul_one] using (Algebra.mul_smul_comm a w (1 : Op))
  rw [hg, hg, map_smulₛₗ, conj_trivial, adjoint_one,
    smul_mul_assoc, one_mul, smul_smul, ← sq, dens_smul,
    Op.det_smul, Op.det_one, mul_one, abs_sq] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 ha) (h.trans (mul_comm _ _))

theorem dens_comp (q : Op) {a : ℝ} (ha : 0 < a)
    (hs : ∀ v : ℂ, ‖h (e v)‖ = a * ‖g v‖) :
    dens g (e.adjoint * q * e) = dens h q * |e.det| := by
  rw [← dens_smul_left _ _ ha.ne', ← dens_mul]
  refine dens_congr _ fun v => ?_
  rw [mul_apply_eq_comp, smul_apply, norm_smul, Real.norm_of_nonneg ha.le, hs]

theorem Op.det_ne_zero_of_conformal {a : ℝ} (ha : 0 < a)
    (hg : g.det ≠ 0) (hs : ∀ v : ℂ, ‖h (e v)‖ = a * ‖g v‖) : e.det ≠ 0 := by
  rw [Op.det_ne_zero_iff_injective]
  change Function.Injective e.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change e v = 0 at hv
  have hv' := hs v
  rw [hv, map_zero, norm_zero, eq_comm, mul_eq_zero, or_iff_right ha.ne', norm_eq_zero] at hv'
  exact (Op.isInvertible hg).injective (hv'.trans (map_zero g).symm)

theorem sqrt_det_le_dens (hg : g.det ≠ 0) (hq : q.IsPositive) :
    √q.det ≤ dens g q := by
  have h := Op.sqrt_det_le (Op.isPositive_conj hq g.inverse)
  rw [Op.sqrt_det_conj, Op.det_inverse, abs_inv, ← div_eq_mul_inv,
    div_le_iff₀ (abs_pos.mpr hg), ← dens_tr] at h
  exact h

-- Extracted from Shared.HarmonicMetric, local lemma in lap_log.
theorem dual_sq (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L Complex.I ^ 2 = ‖L‖ ^ 2 := by
  simpa [Fin.sum_univ_two] using
    Complex.orthonormalBasisOneI.sum_sq_inner_left ((InnerProductSpace.toDual ℝ ℂ).symm L)

theorem dens_real (g : Op) (l : ℂ →L[ℝ] ℝ) :
    dens g (l.adjoint.comp l) = ‖l.comp g.inverse‖ ^ 2 / 2 * |g.det| := by
  rw [dens, quad_adjoint_comp_self, quad_adjoint_comp_self, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs, ← dual_sq]
  rfl

theorem det_real (l : ℂ →L[ℝ] ℝ) : (l.adjoint.comp l).det = 0 := by
  by_contra h
  have hin : Function.Injective l.toLinearMap :=
    Function.Injective.of_comp (f := l.adjoint) (Op.isInvertible h).injective
  have := LinearMap.finrank_le_finrank_of_injective hin
  rw [Op.finrank, Module.finrank_self] at this
  exact absurd this (by decide)

theorem dens_mono {p : Op} (g : Op) (h : ∀ v, quad p v ≤ quad q v) :
    dens g p ≤ dens g q :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)) (abs_nonneg _)

theorem Op.norm_inverse_sq (g : Op) :
    ‖g.inverse‖ ^ 2 * |g.det| = ‖g‖ ^ 2 / |g.det| := by
  rw [Op.norm_inverse]
  by_cases hg : g.det = 0
  · simp [hg]
  · field_simp

theorem dens_le (g q : Op) :
    dens g q ≤ ‖q‖ * (‖g‖ ^ 2 / |g.det|) := by
  have h (v : ℂ) (hv : ‖v‖ = 1) : quad q (g.inverse v) ≤ ‖q‖ * ‖g.inverse‖ ^ 2 := by
    apply (abs_le.mp (abs_quad_le _ _)).2.trans
    have hb := g.inverse.le_opNorm v
    rw [hv, mul_one] at hb
    gcongr
  rw [dens, ← Op.norm_inverse_sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_le_iff₀ (by norm_num), mul_two]
  exact add_le_add (h _ norm_one) (h _ Complex.norm_I)

theorem dens_one_le (q : Op) :
    dens 1 q ≤ ‖q‖ := by simpa [Op.det_one] using dens_le 1 q

theorem Op.sqrt_det_le_norm (q : Op) :
    √q.det ≤ ‖q‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg _, (le_abs_self _).trans (Op.abs_det_le q)⟩

theorem Op.sqrt_det_gram (hg : g.det ≠ 0) (hq : q.IsPositive) :
    let G := g.adjoint * g
    let T := G.inverse * q
    √q.det = √T.det * √G.det ∧ 0 ≤ T.det := by
  intro G T
  have hG : 0 < G.det := (Op.det_gram g).symm ▸ sq_pos_of_ne_zero hg
  have hT : T.det = G.det⁻¹ * q.det := by
    rw [Op.det_mul G.inverse q, Op.det_inverse]
  rw [hT, ← Real.sqrt_mul' _ hG.le, mul_comm _ q.det, mul_assoc,
    inv_mul_cancel₀ hG.ne', mul_one]
  exact ⟨rfl, mul_nonneg (Op.det_nonneg hq) (inv_nonneg.mpr hG.le)⟩

theorem Op.continuousAt_inverse (hg : g.det ≠ 0) : ContinuousAt inverse g :=
  ((Op.isInvertible hg).contDiffAt_map_inverse (n := 0)).continuousAt

open Filter
open scoped Topology

theorem continuous_quad : Continuous (fun p : Op × ℂ => quad p.1 p.2) :=
  (continuous_fst.clm_apply continuous_snd).inner continuous_snd

theorem tendsto_dens {ι : Type*} {l : Filter ι} {G Q : ι → Op}
    (hG : Tendsto G l (𝓝 g)) (hQ : Tendsto Q l (𝓝 q)) (hg : g.det ≠ 0) :
    Tendsto (fun i => dens (G i) (Q i)) l (𝓝 (dens g q)) := by
  have hi := (Op.continuousAt_inverse hg).tendsto.comp hG
  have h (v : ℂ) := hi.eval_const v
  have qv (v : ℂ) := (continuous_quad.tendsto _).comp (hQ.prodMk_nhds (h v))
  exact (((qv _).add (qv _)).div_const _).mul
    ((continuous_det.tendsto _).comp hG).abs

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
