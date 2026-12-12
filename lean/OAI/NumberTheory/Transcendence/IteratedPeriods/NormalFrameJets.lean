module

public import OAI.Analysis.LaplacianJets
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskFrameJetBounds
import OAI.NumberTheory.Transcendence.Shared.HarmonicMetric
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential normal form for frame motion jets

A local frame jet is modeled by the exponential of a holomorphic-linear
generator plus its adjoint. We use the exponential model to pull back
jet bounds along holomorphic maps, translate frames, and estimate the
Laplacian of the logarithmic frame size in Frobenius norm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet

open Matrix Filter Topology Laplacian InnerProductSpace OAI.Analysis
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]
open MumfordTate.Spec (Mat)

section
variable (M : Mat n)

/-- Generator for the model motion. -/
def generator : ℂ →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z • M + star (z • M)
    map_add' := by
      intros; rw [add_smul, star_add]; abel
    map_smul' := by
      intros; rw [smul_assoc, star_smul, star_trivial, ← smul_add]; rfl }

/-- The model motion for the given tangent. -/
def exponential (z : ℂ) : Mat n := NormedSpace.exp (generator M z)

omit [DecidableEq n] [Fintype n] in
lemma generator_apply (v) : generator M v = v • M + star (v • M) := rfl

omit [DecidableEq n] [Fintype n] in
lemma generator_neg (v) : generator (-M) v = -(generator M v) := by
  rw [generator_apply, generator_apply, smul_neg, star_neg, neg_add]

lemma norm_generator_le (v) (h : ‖v‖ = 1) : ‖generator M v‖ ≤ 2 * ‖M‖ := by
  rw [generator_apply]
  exact (norm_add_le _ _).trans_eq (by rw [norm_star, norm_smul, h]; ring)

lemma exponential_zero : exponential M 0 = 1 := by simp [exponential]

lemma exponential_mul_neg (z) : exponential M z * exponential (-M) z = 1 := by
  rw [exponential, exponential, generator_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (generator M z)).neg_right),
      add_neg_cancel, NormedSpace.exp_zero]

lemma exponential_neg_mul (z) : exponential (-M) z * exponential M z = 1 := by simpa using exponential_mul_neg (-M) z

lemma exponential_contDiffAt : ContDiffAt ℝ 2 (exponential M) 0 :=
  (NormedSpace.exp_analytic _).contDiffAt.comp _ (generator M).contDiff.contDiffAt

lemma fderiv_exponential : fderiv ℝ (exponential M) 0 = generator M := by
  have d : HasFDerivAt NormedSpace.exp (1 : Mat n →L[ℝ] Mat n) (generator M 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  exact (d.comp _ (generator M).hasFDerivAt).fderiv

local notation "ii" => Complex.I

lemma laplacian_mul {f g : ℂ → Mat n} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    Δ (fun z => f z * g z) 0 = f 0 * Δ g 0 + Δ f 0 * g 0 +
      (2 : ℝ) • (fderiv ℝ f 0 1 * fderiv ℝ g 0 1 +
        fderiv ℝ f 0 ii * fderiv ℝ g 0 ii) := by
  simpa using! Lap.bilin Complex.orthonormalBasisOneI (ContinuousLinearMap.mul ℝ _) hf hg

lemma laplacian_exponential : Δ (exponential M) 0 = generator M 1 * generator M 1 + generator M ii * generator M ii := by
  have same : Δ (exponential (-M)) 0 = Δ (exponential M) 0 := by
    rw [show exponential (-M) = exponential M ∘ (fun z => -z) by
      funext z
      simp only [Function.comp_apply, exponential, generator_neg, map_neg]]
    rw [SameLaplacianJet.lap_comp (by simpa using exponential_contDiffAt M) (by fun_prop)]
    simp
  have p := laplacian_mul (exponential_contDiffAt M) (exponential_contDiffAt (-M))
  rw [funext (exponential_mul_neg M), laplacian_const, Pi.zero_apply,
      exponential_zero, exponential_zero, one_mul, mul_one, same, fderiv_exponential, fderiv_exponential, generator_neg, generator_neg,
      mul_neg, mul_neg, ← neg_add, smul_neg, ← two_smul ℝ, ← sub_eq_add_neg,
      ← smul_sub] at p
  exact sub_eq_zero.mp ((smul_eq_zero.mp p.symm).resolve_left (by norm_num))

lemma generator_mixed (N : Mat n) :
    generator M 1 * N + generator M ii * (ii • N) = star M * N + star M * N := by
  rw [generator_apply, generator_apply, star_smul, star_smul, star_one, one_smul, one_smul,
    Complex.star_def, Complex.conj_I, add_mul, mul_smul_comm,
    ← smul_mul_assoc, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, neg_one_smul, one_smul, add_mul, neg_mul]
  abel

lemma laplacian_exponential_mixed :
    Δ (exponential M) 0 = (2 : ℂ) • (star M * M + M * star M) := by
  have h' : generator M 1 * star M + generator M ii * (-(ii • star M)) =
      M * star M + M * star M := by
    rw [mul_neg, ← neg_mul,
      show generator M 1 = generator (star M) 1 by simp [generator_apply, add_comm],
      show -(generator M ii) = generator (star M) ii by simp [generator_apply, add_comm],
      generator_mixed, star_star]
  rw [laplacian_exponential]
  nth_rw 2 [generator_apply]
  nth_rw 3 [generator_apply]
  rw [one_smul, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    mul_add, mul_add, add_add_add_comm, generator_mixed, h', two_smul]
  abel

lemma norm_laplacian_exponential_le : ‖Δ (exponential M) 0‖ ≤ 4 * ‖M‖ ^ 2 := by
  rw [laplacian_exponential_mixed, norm_smul]
  calc
    _ ≤ ‖(2 : ℂ)‖ * (‖star M‖ * ‖M‖ + ‖M‖ * ‖star M‖) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = _ := by rw [norm_star, Complex.norm_ofNat]; ring

end

variable {M : Mat n} {d : n → ℕ} {A : ℂ → Set (GL n ℂ)} {z : ℂ} {g : GL n ℂ} {s : ℝ}

lemma hasExponentialJet_iff : HasExponentialJet A z g M ↔
    ∃ f : ℂ → GL n ℂ, (∀ᶠ w in 𝓝 0, f w ∈ A (z + w)) ∧
      SameLaplacianJet (fun w => (f w).val) (fun w => g.val * exponential M w) := by
  have fact (w) : NormedSpace.exp (-(w • M + star (w • M))) = exponential (-M) w := by
    rw [exponential, generator_neg, generator_apply]
  simp only [HasExponentialJet, fact]
  constructor
  · rintro ⟨f, rfl, hf, c, d, l⟩
    refine ⟨f, hf, ?_⟩
    have h := (SameLaplacianJet.flat_iff (f 0).val).mpr ⟨c.mul (exponential_contDiffAt (-M)),
        by rw [exponential_zero, mul_one], d, l⟩
    simpa only [mul_assoc, exponential_neg_mul, mul_one] using h.mul (.refl (exponential_contDiffAt M))
  · rintro ⟨f, hf, h⟩
    refine ⟨f, Units.ext (by simpa [exponential_zero] using h.value), hf, h.left, ?_⟩
    have t := h.mul (.refl (exponential_contDiffAt (-M)))
    simp only [mul_assoc, exponential_mul_neg, mul_one, SameLaplacianJet.flat_iff] at t
    exact t.2.2

lemma transfer {A' : ℂ → Set (GL n ℂ)} (h : GL n ℂ) (j : BoundedFrameJet d A z g s)
    (incl : ∀ᶠ w in 𝓝 z, ∀ u ∈ A w, h * u ∈ A' w) :
    BoundedFrameJet d A' z (h * g) s := by
  obtain ⟨M, m, b, j⟩ := j
  obtain ⟨f, hf, t⟩ := hasExponentialJet_iff.mp j
  refine ⟨M, m, b, hasExponentialJet_iff.mpr ⟨fun w => h * f w, ?_, ?_⟩⟩
  · have l : Tendsto (z + ·) (𝓝 0) (𝓝 z) := by
      simpa using (tendsto_id : Tendsto (fun w : ℂ => w) (𝓝 0) (𝓝 0)).const_add z
    filter_upwards [hf, l.eventually incl] with w hw i using i _ hw
  · simpa [mul_assoc] using (SameLaplacianJet.const h.val).mul t

lemma precomp {φ : ℂ → ℂ} (j : BoundedFrameJet d A (φ z) g s)
    (hφ : AnalyticAt ℂ φ z) :
    BoundedFrameJet d (A ∘ φ) z g (s * ‖deriv φ z‖ ^ 2) := by
  obtain ⟨M, m, b, j⟩ := j
  obtain ⟨f, hf, t⟩ := hasExponentialJet_iff.mp j
  let ψ w := φ (z + w) - φ z
  have e : ψ 0 = 0 := by simp [ψ]
  have k : AnalyticAt ℂ φ (z + 0) := by simpa
  have c : AnalyticAt ℂ ψ 0 :=
    (k.comp (f := (z + ·)) (by fun_prop)).sub analyticAt_const
  have v : deriv ψ 0 = deriv φ z := by
    have a := (k.differentiableAt.hasDerivAt.comp _ ((hasDerivAt_id' _).const_add z)).sub_const (φ z)
    simpa [ψ, Function.comp_def] using a.deriv
  refine ⟨deriv φ z • M, m.smul _, ?_, hasExponentialJet_iff.mpr ⟨f ∘ ψ, ?_, ?_⟩⟩
  · rw [norm_smul, mul_pow, mul_comm]
    gcongr
  · have l : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa [e] using c.continuousAt.tendsto
    filter_upwards [l.eventually hf] with w hw
    simpa [ψ] using hw
  · refine (t.precomp c e).trans ((SameLaplacianJet.const g.val).mul ?_)
    have q := (SameLaplacianJet.tangent c e).postcomp (u := exponential M) (by simpa using exponential_contDiffAt M)
    simpa only [v, exponential, generator_apply, mul_smul] using! q

private lemma frobenius_inner : ∃ B : Mat n →L[ℝ] Mat n →L[ℝ] ℝ,
    (∀ x, B x x = ‖x‖ ^ 2) ∧ ∀ x y, B x y ≤ ‖x‖ * ‖y‖ := by
  let H := PiLp 2 (fun _ : n => EuclideanSpace ℂ n)
  let L : Mat n →ₗᵢ[ℝ] H := {
    toFun := fun a => .toLp 2 (fun i => .toLp 2 (a i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }
  let b : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  exact ⟨b.bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap,
    fun x => real_inner_self_eq_norm_sq (L x),
    fun x y => le_trans (le_abs_self _) (norm_inner_le_norm (𝕜 := ℝ) (L x) (L y))⟩

lemma contDiff_normSq : ContDiff ℝ 2 (fun x : Mat n => ‖x‖ ^ 2) := by
  obtain ⟨B, h, _⟩ := frobenius_inner (n := n)
  simp_rw [← h]
  fun_prop

private lemma laplacian_normSq_le (M : Mat n) (L : Mat n →L[ℝ] Mat n)
    (h : ∀ x, ‖L x‖ ≤ ‖L 1‖ * ‖x‖) :
    Δ (fun w => ‖L (exponential M w)‖ ^ 2) 0 ≤ 24 * ‖M‖ ^ 2 * ‖L 1‖ ^ 2 := by
  obtain ⟨B, q, b⟩ := frobenius_inner (n := n)
  have t := Lap.bilin Complex.orthonormalBasisOneI (B.bilinearComp L L) (exponential_contDiffAt M) (exponential_contDiffAt M)
  change Δ (fun w => B (L (exponential M w)) (L (exponential M w))) 0 =
    B (L (exponential M 0)) (L (Δ (exponential M) 0)) + B (L (Δ (exponential M) 0)) (L (exponential M 0)) +
    2 * ∑ i, B (L (fderiv ℝ (exponential M) 0 (Complex.orthonormalBasisOneI i)))
      (L (fderiv ℝ (exponential M) 0 (Complex.orthonormalBasisOneI i))) at t
  rw [exponential_zero, fderiv_exponential] at t
  simp [q] at t
  have d v (e : ‖v‖ = 1) : ‖L (generator M v)‖ ≤ ‖L 1‖ * (2 * ‖M‖) :=
    (h _).trans (by gcongr; exact norm_generator_le _ _ e)
  have l : ‖L (Δ (exponential M) 0)‖ ≤ ‖L 1‖ * (4 * ‖M‖ ^ 2) :=
    (h _).trans (by gcongr; exact norm_laplacian_exponential_le M)
  let u := ‖L 1‖ * (2 * ‖M‖)
  let v := ‖L 1‖ * (4 * ‖M‖ ^ 2)
  rw [t]
  calc
    _ ≤ ‖L 1‖ * v + v * ‖L 1‖ + 2 * (u ^ 2 + u ^ 2) := by
        have da := d 1 (by simp)
        have di := d Complex.I (by simp)
        gcongr
        · exact (b _ _).trans (by gcongr)
        · exact (b _ _).trans (by gcongr)
    _ = _ := by dsimp [u, v]; ring

lemma inverse_exponential (M : Mat n) (w) : Ring.inverse (exponential M w) = exponential (-M) w :=
  Ring.inverse_unit ⟨_, _, exponential_mul_neg M w, exponential_neg_mul M w⟩

/-- Estimate for an actual path of frames with specified motion jet. -/
private lemma laplacian_frameLogSize_le (f : ℂ → GL n ℂ)
    (h : SameLaplacianJet (fun w => (f w).val) (fun w => g.val * exponential M w)) :
    ContDiffAt ℝ 2 (frameLogSize ∘ f) 0 ∧ Δ (frameLogSize ∘ f) 0 ≤ 24 * ‖M‖ ^ 2 := by
  have inv : SameLaplacianJet (fun w => ((f w)⁻¹).val) (fun w => exponential (-M) w * (g⁻¹).val) := by
    have ci : ContDiffAt ℝ 2 Ring.inverse (g.val * exponential M 0) := by
      rw [exponential_zero, mul_one]
      exact contDiffAt_ringInverse ℝ g
    simpa only [Ring.inverse_mul (Or.inl g.isUnit), Ring.inverse_unit, inverse_exponential]
      using h.postcomp ci
  have p := h.postcomp contDiff_normSq.contDiffAt
  have q := inv.postcomp contDiff_normSq.contDiffAt
  let P := fun w => ‖(f w).val‖ ^ 2
  let Q := fun w => ‖((f w)⁻¹).val‖ ^ 2
  have lp : Δ P 0 ≤ 24 * ‖M‖ ^ 2 * P 0 := by
    unfold P
    rw [p.lap, p.value, exponential_zero, mul_one]
    let L : Mat n →L[ℝ] Mat n := ContinuousLinearMap.mul ℝ _ g.val
    have e : L 1 = g.val := mul_one _
    refine (laplacian_normSq_le M L ?_).trans_eq (by rw [e])
    intro x; rw [e]; exact norm_mul_le _ _
  have lq : Δ Q 0 ≤ 24 * ‖M‖ ^ 2 * Q 0 := by
    unfold Q
    rw [q.lap, q.value, exponential_zero, one_mul]
    let L : Mat n →L[ℝ] Mat n := (ContinuousLinearMap.mul ℝ _).flip (g⁻¹).val
    have e : L 1 = (g⁻¹).val := one_mul _
    refine (laplacian_normSq_le (-M) L ?_).trans_eq (by rw [e, norm_neg])
    intro x; rw [e, mul_comm]; exact norm_mul_le _ _
  let V := (fun _ : ℂ => (1 : ℝ)) + P + Q
  have cP : ContDiffAt ℝ 2 P 0 := p.left
  have cQ : ContDiffAt ℝ 2 Q 0 := q.left
  have c₁ : ContDiffAt ℝ 2 (fun _ : ℂ => (1 : ℝ)) 0 := contDiffAt_const
  have c : ContDiffAt ℝ 2 V 0 := (c₁.add cP).add cQ
  have vl : Δ V 0 ≤ 24 * ‖M‖ ^ 2 * V 0 := by
    have c' : ContDiffAt ℝ 2 ((fun _ => 1) + P) 0 := c₁.add cP
    rw [c'.laplacian_add cQ, c₁.laplacian_add cP, laplacian_const]
    simp only [V, Pi.add_apply, Pi.zero_apply]
    linarith only [lp, lq, sq_nonneg ‖M‖]
  have v : 0 < V 0 := by simp only [V, P, Q, Pi.add_apply]; positivity
  refine ⟨c.log v.ne', ?_⟩
  change Δ (fun w => Real.log (V w)) 0 ≤ _
  rw [HarmonicMetric.lap_log c v.ne', div_le_iff₀ (by positivity), sq (V 0), ← mul_assoc]
  exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_right vl v.le)

lemma growth {V : ℂ → ℝ} (j : BoundedFrameJet d A z g s)
    (e : ∀ᶠ w in 𝓝 z, ∀ u ∈ A w, V w = frameLogSize u) :
    ContDiffAt ℝ 2 V z ∧ Δ V z ≤ 100 * s := by
  obtain ⟨M, _, b, j⟩ := j
  obtain ⟨f, hf, h⟩ := hasExponentialJet_iff.mp j
  obtain ⟨c, l⟩ := laplacian_frameLogSize_le f h
  have t : Tendsto (· - z) (𝓝 z) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 z)).sub_const z
  have a : AnalyticAt ℂ (· - z) z := by fun_prop
  have eq : V =ᶠ[𝓝 z] (frameLogSize ∘ f) ∘ (· - z) := by
    filter_upwards [e, t.eventually hf] with w ew hw using ew _ (by simpa using hw)
  have c' : ContDiffAt ℝ 2 (frameLogSize ∘ f) (z - z) := by simpa
  refine ⟨(c'.comp z (f := (· - z)) a.harmonicAt.1).congr_of_eventuallyEq eq, ?_⟩
  rw [(laplacian_congr_nhds eq).self_of_nhds, SameLaplacianJet.lap_comp (φ := (· - z)) c' a]
  simp
  linarith only [b, l, sq_nonneg ‖M‖]

end OAI.NumberTheory.Transcendence.IteratedPeriods.NormalFrameJet
