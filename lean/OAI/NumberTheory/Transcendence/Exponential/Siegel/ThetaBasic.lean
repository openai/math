module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Elementary analysis of Siegel space and theta series

Matrix calculus, theta term identities, translations and convergence.
For convergence we reduce to the one-variable Gaussian bound from Mathlib.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)
open MatrixAnalytic Filter Topology
open scoped Real

variable {g : ℕ} {τ : Mat g}

/-! ## The period coordinates -/

lemma analyticAt_cx {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    AnalyticAt ℝ cx A := by
  have hid : AnalyticAt ℝ id A := analyticAt_id
  exact analyticAt_matrix_iff.mpr fun i j =>
    (Complex.ofRealCLM.analyticAt _).comp (hid.matrix_apply i j)

lemma analyticAt_X (τ : Mat g) : AnalyticAt ℝ X τ := by
  have hid : AnalyticAt ℝ id τ := analyticAt_id
  exact analyticAt_matrix_iff.mpr fun i j =>
    (Complex.reCLM.analyticAt _).comp (hid.matrix_apply i j)

lemma analyticAt_Y (τ : Mat g) : AnalyticAt ℝ Y τ := by
  have hid : AnalyticAt ℝ id τ := analyticAt_id
  exact analyticAt_matrix_iff.mpr fun i j =>
    (Complex.imCLM.analyticAt _).comp (hid.matrix_apply i j)

lemma analyticAt_W (τ : Mat g) : AnalyticAt ℂ W τ :=
  analyticAt_id.fromCols analyticAt_const

lemma IsSiegel.analyticAt_C (h : IsSiegel τ) : AnalyticAt ℝ C τ := by
  have hx := analyticAt_X τ
  have hy := analyticAt_Y τ
  have hi := hy.matrix_inv h.2.isUnit
  unfold C
  fun_prop

lemma Valid.analyticAt_ofC {S : EndMat g} (h : Valid S) : AnalyticAt ℝ ofC S := by
  have hid : AnalyticAt ℝ id S := analyticAt_id
  have hi := hid.toBlocks₁₂.matrix_inv h.topRight_pos.isUnit
  exact ((analyticAt_cx _).comp (hi.matrix_mul hid.toBlocks₁₁)).fun_add
    (analyticAt_const.fun_smul ((analyticAt_cx _).comp hi))

lemma continuous_X : Continuous (X (g := g)) :=
  continuous_iff_continuousAt.mpr fun τ => (analyticAt_X τ).continuousAt

lemma continuous_Y : Continuous (Y (g := g)) :=
  continuous_iff_continuousAt.mpr fun τ => (analyticAt_Y τ).continuousAt

lemma continuous_W : Continuous (W (g := g)) :=
  continuous_iff_continuousAt.mpr fun τ => (analyticAt_W τ).continuousAt

lemma IsSiegel.eventually (h : IsSiegel τ) : ∀ᶠ z in 𝓝 τ, z.IsSymm → IsSiegel z := by
  filter_upwards [continuous_Y.continuousAt.eventually (eventually_posDef h.2)] with z hz hs
  exact ⟨hs, hz (hs.map _)⟩

/-! ## The summand -/

lemma θexp_ne_zero (τ : Mat g) (z u) : θexp τ z u ≠ 0 := Complex.exp_ne_zero _

lemma analyticAt_θexp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {f : E → Mat g} {z u : E → Fin g → ℂ}
    (hf : AnalyticAt ℂ f x) (hz : AnalyticAt ℂ z x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun y => θexp (f y) (z y) (u y)) x := by
  unfold θexp
  fun_prop

lemma θexp_add_z (τ : Mat g) (z w u) :
    θexp τ (z + w) u =
      Complex.exp (2 * π * I * (u ⬝ᵥ w)) * θexp τ z u := by
  unfold θexp
  rw [← Complex.exp_add, dotProduct_add]
  congr 1; ring

lemma quad_transpose {m n : Type*} [Fintype m] [Fintype n]
    {R : Type*} [NonUnitalCommSemiring R]
    (A : Matrix m n R) (x : n → R) (y : m → R) :
    x ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma θexp_add' (τ : Mat g) (z u v) :
    θexp τ z (u + v) =
      θexp τ z v * θexp τ (z + (2 : ℂ)⁻¹ • ((τ + τᵀ) *ᵥ v)) u := by
  unfold θexp
  rw [← Complex.exp_add]
  congr 1
  simp only [mulVec_add, add_mulVec, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul, quad_transpose]
  ring

lemma θexp_add (h : τ.IsSymm) (z u v) :
    θexp τ z (u + v) = θexp τ z v * θexp τ (z + τ *ᵥ v) u := by
  rw [θexp_add', h.eq, add_mulVec, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-! ## Shifts

These identities between series values use only multiplication
and reindexing, so are robust even before proving summability.
-/

lemma θ_shift (h : τ.IsSymm) (a b s t z) :
    θ (a + s) (b + t) τ z = θexp τ (z + (b + t)) s * θ a b τ (z + (τ *ᵥ s + t)) := by
  unfold θ
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold θterm
  rw [← add_assoc _ a, θexp_add h]
  rw [show z + (b + t) + τ *ᵥ s = z + (τ *ᵥ s + t) + b by abel]

lemma θ_shift_left_int (τ : Mat g) (a b z) (s : Fin g → ℤ) :
    θ (a + (fun i => (s i : ℂ))) b τ z = θ a b τ z := by
  unfold θ
  rw [← (Equiv.addRight s).tsum_eq (θterm a b τ z)]
  refine tsum_congr fun n => ?_
  unfold θterm
  congr 1
  ext i
  simp; ring

lemma θ_shift_right_int (τ : Mat g) (a b z) (t : Fin g → ℤ) :
    θ a (b + (fun i => (t i : ℂ))) τ z =
      Complex.exp (2 * π * I * (a ⬝ᵥ (fun i => (t i : ℂ)))) * θ a b τ z := by
  unfold θ
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : Complex.exp
      (2 * π * I * ((fun i => (n i : ℂ)) ⬝ᵥ (fun i => (t i : ℂ)))) = 1 := by
    rw [mul_comm]
    simpa [dotProduct] using Complex.exp_int_mul_two_pi_mul_I (n ⬝ᵥ t)
  unfold θterm
  rw [← add_assoc, θexp_add_z, add_dotProduct, mul_add, Complex.exp_add, e, one_mul]

lemma θ_shift_int (τ : Mat g) (a b z) (s t : Fin g → ℤ) :
    θ (a + (fun i => (s i : ℂ))) (b + (fun i => (t i : ℂ))) τ z =
      Complex.exp (2 * π * I * (a ⬝ᵥ (fun i => (t i : ℂ)))) * θ a b τ z := by
  rw [θ_shift_left_int, θ_shift_right_int]

/-- Rational phase. -/
def phase (r : ℚ) : ℂ := Complex.exp (2 * π * I * r)

lemma phase_add (r s : ℚ) : phase (r + s) = phase r * phase s := by
  simp [phase, mul_add, Complex.exp_add]

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]
@[simp] lemma phase_neg (r : ℚ) : phase (-r) = (phase r)⁻¹ := by
  simp [phase, Complex.exp_neg]
@[simp] lemma phase_ne_zero (r : ℚ) : phase r ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  rw [Rat.cast_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma phase_pow (r : ℚ) (n : ℕ) : phase r ^ n = phase (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, phase_add]

lemma phase_pow_den (r : ℚ) : phase r ^ r.den = 1 := by
  rw [phase_pow, Rat.den_mul_eq_num, phase_int]

lemma phase_mem (r : ℚ) : phase r ∈ qbar := by
  rw [qbar, mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow r.den_pos
  rw [phase_pow_den]
  exact isAlgebraic_one

lemma phase_dot (r s : Fin g → ℚ) :
    Complex.exp (2 * π * I * ((fun i => (r i : ℂ)) ⬝ᵥ (fun i => (s i : ℂ)))) =
      phase (r ⬝ᵥ s) := by simp [dotProduct, phase]

lemma θχ_shift_int (τ : Mat g) (χ : TChar g) (z) (s t : Fin g → ℤ) :
    θχ (χ + ((fun i => (s i : ℚ)), (fun i => (t i : ℚ)))) τ z =
      phase (χ.1 ⬝ᵥ (fun i => (t i : ℚ))) * θχ χ τ z := by
  simpa [θχ, phase, dotProduct, Pi.add_def] using
    θ_shift_int τ (fun i => (χ.1 i : ℂ)) (fun i => (χ.2 i : ℂ)) z s t

/-- Rational translation formula, exhibiting a factor common to all χ. -/
lemma θχ_translate (h : τ.IsSymm) (χ : TChar g) (s t : Fin g → ℚ) (z) :
    θχ χ τ (z + (τ *ᵥ (fun i => (s i : ℂ)) + (fun i => (t i : ℂ)))) =
      (θexp τ z (fun i => (s i : ℂ)))⁻¹ * phase (-(s ⬝ᵥ (χ.2 + t))) *
        θχ (χ + (s, t)) τ z := by
  let sc := fun i => (s i : ℂ)
  let tc := fun i => (t i : ℂ)
  have he : θχ (χ + (s, t)) τ z =
      phase (s ⬝ᵥ (χ.2 + t)) * θexp τ z sc * θχ χ τ (z + (τ *ᵥ sc + tc)) := by
    have e := θ_shift h (fun i => (χ.1 i : ℂ)) (fun i => (χ.2 i : ℂ)) sc tc z
    rw [θexp_add_z] at e
    simpa [θχ, phase, dotProduct, sc, tc, Pi.add_def] using e
  rw [he, phase_neg, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right₀ (phase_ne_zero _),
    inv_mul_cancel₀ (θexp_ne_zero τ z sc), one_mul]

lemma θχ_translate_int (h : τ.IsSymm) (χ : TChar g) (s t : Fin g → ℤ) (z) :
    θχ χ τ (z + (τ *ᵥ (fun i => (s i : ℂ)) + (fun i => (t i : ℂ)))) =
      (θexp τ z (fun i => (s i : ℂ)))⁻¹ *
        phase (χ.1 ⬝ᵥ (fun i => (t i : ℚ)) - χ.2 ⬝ᵥ (fun i => (s i : ℚ))) *
          θχ χ τ z := by
  let sq := fun i => (s i : ℚ)
  let tq := fun i => (t i : ℚ)
  have ei : phase (sq ⬝ᵥ tq) = 1 := by
    simpa [dotProduct, sq, tq] using phase_int (s ⬝ᵥ t)
  have e := θχ_translate h χ (fun i => (s i : ℚ)) (fun i => (t i : ℚ)) z
  rw [θχ_shift_int τ χ z s t, dotProduct_add, dotProduct_comm _ χ.2,
    phase_neg, phase_add, ei, mul_one] at e
  push_cast at e
  rw [e, sub_eq_add_neg, phase_add, phase_neg]
  ring

/-! ## Convergence estimates -/

lemma summable_fin_prod {α : Type*} {f : α → ℝ} (hf : Summable f) (h0 : ∀ a, 0 ≤ f a)
    (g : ℕ) : Summable (fun n : Fin g → α => ∏ i, f (n i)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (g+1) => α)).summable_iff]
    simpa [Function.comp_def, Fin.prod_univ_succ] using
      hf.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg (fun _ _ => h0 _))

def gauss (T S : ℝ) (n : Fin g → ℤ) : ℝ :=
  ∏ i, Real.exp (-π * (T * (n i : ℝ)^2 - 2 * S * |(n i : ℝ)|))

lemma gauss_summable {T : ℝ} (hT : 0 < T) (S : ℝ) (g : ℕ) :
    Summable (gauss (g := g) T S) := by
  let f (n : ℤ) := Real.exp (-π * (T * (n : ℝ)^2 - 2 * S * |(n : ℝ)|))
  apply summable_fin_prod (f := f)
  · simpa [f] using summable_pow_mul_jacobiTheta₂_term_bound S hT 0
  · exact fun _ => (Real.exp_pos _).le

lemma norm_θexp_real (τ : Mat g) (z) (u : Fin g → ℝ) :
    ‖θexp τ z (Complex.ofReal ∘ u)‖ =
      Real.exp (-π * (u ⬝ᵥ Y τ *ᵥ u + 2 * (u ⬝ᵥ (Complex.im ∘ z)))) := by
  simp [θexp, Complex.norm_exp, dotProduct, mulVec, Y_apply]

/-- Uniform summable majorant for terms without first characteristic. -/
lemma norm_θexp_le {T S : ℝ} (hT : ∀ x, T * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y τ *ᵥ x)
    {z : Fin g → ℂ} (hS : ∀ i, |(z i).im| ≤ S) (n : Fin g → ℤ) :
    ‖θexp τ z (fun i => (n i : ℂ))‖ ≤ gauss T S n := by
  let u := fun i => (n i : ℝ)
  rw [show (fun i => (n i : ℂ)) = Complex.ofReal ∘ u by ext; simp [u],
      norm_θexp_real, gauss, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
  rw [Finset.sum_sub_distrib, sub_eq_add_neg]
  apply add_le_add
  · simpa [dotProduct, sq, u, Finset.mul_sum] using hT u
  · rw [← Finset.sum_neg_distrib, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he := neg_abs_le (u i * (z i).im)
    rw [abs_mul] at he
    change -(2 * S * |u i|) ≤ 2 * (u i * (z i).im)
    linarith [mul_le_mul_of_nonneg_left (hS i) (abs_nonneg (u i))]

lemma IsSiegel.eventually_lower (h : IsSiegel τ) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ z in 𝓝 τ, ∀ x, T * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y z *ᵥ x := by
  obtain ⟨c, hc, he⟩ := eventually_uniform_posDef h.2
  let T := c / ((g : ℝ) + 1)
  have ht : 0 < T := div_pos hc (by positivity)
  refine ⟨T, ht, ?_⟩
  filter_upwards [continuous_Y.continuousAt.eventually he] with z hz x
  have hsum : x ⬝ᵥ x ≤ (g : ℝ) * ‖x‖ ^ 2 := calc
    _ ≤ ∑ _i : Fin g, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq, ← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) _
    _ = _ := by simp
  calc
    _ ≤ T * (((g : ℝ) + 1) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans (by gcongr; simp)) ht.le
    _ = c * ‖x‖ ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ c (by positivity : (g : ℝ) + 1 ≠ 0)]
    _ ≤ _ := hz x

lemma θterm_majorant {A : Type*} [TopologicalSpace A] {x : A} {f : A → Mat g}
    {a b z : A → Fin g → ℂ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hf : ContinuousAt f x) (hs : IsSiegel (f x)) (hz : ContinuousAt z x) :
    ∃ M : (Fin g → ℤ) → ℝ, Summable M ∧ ∀ᶠ y in 𝓝 x,
      ∀ n, ‖θterm (a y) (b y) (f y) (z y) n‖ ≤ M n := by
  obtain ⟨T, hT, he⟩ := hs.eventually_lower
  let w := fun y => z y + b y + (2 : ℂ)⁻¹ • ((f y + (f y)ᵀ) *ᵥ a y)
  let u := fun y => θexp (f y) (z y + b y) (a y)
  have hw : ContinuousAt w x := by unfold w; fun_prop
  have hu : ContinuousAt u x := by unfold u θexp; fun_prop
  obtain ⟨S, hS⟩ := exists_gt ‖w x‖
  obtain ⟨D, hD⟩ := exists_gt ‖u x‖
  refine ⟨fun n => D * gauss T S n, (gauss_summable hT S g).mul_left D, ?_⟩
  filter_upwards [hf.eventually he, hw.norm.eventually (gt_mem_nhds hS),
    hu.norm.eventually (gt_mem_nhds hD)] with y hy hwy huy n
  rw [θterm, θexp_add', norm_mul]
  refine mul_le_mul huy.le (norm_θexp_le hy ?_ n) (norm_nonneg _) ((norm_nonneg _).trans hD.le)
  exact fun i => (Complex.abs_im_le_norm (w y i)).trans ((norm_le_pi_norm (w y) i).trans hwy.le)

lemma IsSiegel.summable (h : IsSiegel τ) (a b z) : Summable (θterm a b τ z) := by
  obtain ⟨M, hm, he⟩ := θterm_majorant (a := fun _ => a) (b := fun _ => b)
    (z := fun _ => z) continuousAt_const continuousAt_const continuousAt_id h continuousAt_const
  exact hm.of_norm_bounded he.self_of_nhds

/-! ## Extracting Fourier coefficients -/

section Fourier

variable {α β : Type*} [AddMonoid β] (e : α → β → ℂ)
    (hadd : ∀ i x y, e i (x + y) = e i x * e i y) (hnorm : ∀ i x, ‖e i x‖ = 1)
include hadd hnorm

lemma fourier_bound (m : α) (hsep : ∀ n, n ≠ m → ∃ b, e n b = -e m b)
    (s : Finset α) (hm : m ∈ s) (c : α → ℂ) (B : ℝ)
    (h : ∀ x, ‖∑ i ∈ s, c i * e i x‖ ≤ B) : ‖c m‖ ≤ B := by
  classical
  rw [← Finset.insert_erase hm] at h
  have hs := Finset.notMem_erase m s
  generalize s.erase m = t at hs h
  induction t using Finset.induction_on generalizing c B with
  | empty => simpa [hnorm] using h 0
  | @insert n t hn ih =>
    rw [Finset.mem_insert, not_or] at hs
    obtain ⟨b, hb⟩ := hsep n (Ne.symm hs.1)
    let d i := c i * (e i b - e n b)
    have hd : d n = 0 := by simp [d]
    have hm' : ‖d m‖ = ‖c m‖ * 2 := by
      rw [show d m = c m * (2 * e m b) by simp [d, hb, two_mul]]
      simp [hnorm]
    suffices ‖d m‖ ≤ B + B by rw [hm'] at this; linarith
    apply ih
    · exact hs.2
    intro x
    let f y := ∑ i ∈ insert m (insert n t), c i * e i y
    have he : ∑ i ∈ insert m (insert n t), d i * e i x = f (b + x) - f x * e n b := by
      unfold f
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hadd]
      unfold d
      ring
    have hnt : n ∉ insert m t := by simp [Ne.symm hs.1, hn]
    rw [Finset.insert_comm, Finset.sum_insert hnt, hd, zero_mul, zero_add] at he
    rw [he]
    refine (norm_sub_le ..).trans (add_le_add (h _) ?_)
    rw [norm_mul, hnorm, mul_one]
    exact h _

/-- Uniqueness (at a frequency m) for an absolutely convergent Fourier series.
Here the separation hypothesis asks that each other character can be made
exactly opposite to the character at m. -/
lemma fourier_unique (m : α) (hsep : ∀ n, n ≠ m → ∃ b, e n b = -e m b)
    (c : α → ℂ) (hc : Summable c)
    (h : ∀ x, ∑' i, c i * e i x = 0) : c m = 0 := by
  refine norm_le_zero_iff.mp (ge_of_tendsto (tendsto_tsum_compl_atTop_zero (fun i => ‖c i‖)) ?_)
  filter_upwards [eventually_ge_atTop ({m} : Finset α)] with s hs
  have hs := hs (Finset.mem_singleton_self m)
  refine fourier_bound e hadd hnorm m hsep s hs c _ (fun x => ?_)
  have hcx : Summable (fun i => c i * e i x) :=
    hc.norm.of_norm_bounded (fun i => by rw [norm_mul, hnorm, mul_one])
  have he := hcx.sum_add_tsum_compl (s := s)
  rw [h] at he
  rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact (hcx.subtype _).norm
  · simp [hnorm]
    exact le_rfl

end Fourier

@[simp] lemma phase_norm (r : ℚ) : ‖phase r‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma phase_half : phase (1/2) = -1 := by
  unfold phase
  push_cast
  rw [show 2 * (π : ℂ) * I * (1/2) = π * I by ring, Complex.exp_pi_mul_I]

lemma phase_unique {α β : Type*} [AddCommMonoid β] [Module ℚ β]
    (e : α → β → ℚ) (ha : ∀ i x y, e i (x + y) = e i x + e i y)
    (hs : ∀ i (r : ℚ) x, e i (r • x) = r * e i x)
    (he : Function.Injective e) (c : α → ℂ) (hc : Summable c)
    (h : ∀ x, ∑' i, c i * phase (e i x) = 0) (m : α) : c m = 0 := by
  refine fourier_unique (fun i x => phase (e i x))
    (by simp [ha, phase_add]) (by simp) m ?_ c hc h
  intro n hn
  obtain ⟨b, hb⟩ := Function.ne_iff.mp (he.ne hn)
  let r := (1 / 2) / (e n b - e m b)
  have hr : r * e n b = 1 / 2 + r * e m b := by
    rw [← sub_eq_iff_eq_add, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr hb)]
  exact ⟨r • b, by rw [hs, hs, hr, phase_add, phase_half, neg_one_mul]⟩

def θfreq (n : Fin g → ℤ) (b : Fin g → ℚ) : ℂ :=
  phase ((fun i => (n i : ℚ)) ⬝ᵥ b)

lemma θfreq_unique (c : (Fin g → ℤ) → ℂ) (hc : Summable c)
    (h : ∀ b, ∑' n, c n * θfreq n b = 0) (m) : c m = 0 := by
  refine phase_unique (fun (n : Fin g → ℤ) (b : Fin g → ℚ) => (fun i => (n i : ℚ)) ⬝ᵥ b)
    (fun _ _ _ => dotProduct_add ..) (fun _ _ _ => dotProduct_smul ..) ?_ c hc h m
  intro n k he
  funext i
  have := congrFun he (Pi.single i 1)
  simpa [dotProduct_single] using this

lemma θterm_zero_first (τ : Mat g) (b : Fin g → ℚ) (z) (n) :
    θterm 0 (fun i => (b i : ℂ)) τ z n = θterm 0 0 τ z n * θfreq n b := by
  unfold θterm
  rw [θexp_add_z, mul_comm]
  simp [θfreq, dotProduct, phase]

lemma θχ_zero_first (τ : Mat g) (b : Fin g → ℚ) (z) :
    θχ (0, b) τ z = θ 0 (fun i => (b i : ℂ)) τ z := by simp [θχ]; rfl

lemma θterm_ne_zero (a b) (τ : Mat g) (z) (n) : θterm a b τ z n ≠ 0 :=
  θexp_ne_zero _ _ _

lemma IsSiegel.exists_theta_nonzero_left_zero (h : IsSiegel τ) (z) :
    ∃ b : Fin g → ℚ, θ 0 (fun i => (b i : ℂ)) τ z ≠ 0 := by
  by_contra! hzero
  refine θterm_ne_zero 0 0 τ z 0 (θfreq_unique _ (h.summable 0 0 z) ?_ 0)
  simpa only [θ, θterm_zero_first] using hzero

lemma IsSiegel.exists_theta_nonzero_left (h : IsSiegel τ) (a z) :
    ∃ b : Fin g → ℚ, θ a (fun i => (b i : ℂ)) τ z ≠ 0 := by
  obtain ⟨b, hb⟩ := h.exists_theta_nonzero_left_zero (z + τ *ᵥ a)
  have he := θ_shift h.1 0 (fun i => (b i : ℂ)) a 0 z
  rw [zero_add, add_zero, add_zero] at he
  exact ⟨b, he.symm ▸ mul_ne_zero (θexp_ne_zero _ _ _) hb⟩

lemma IsSiegel.exists_theta_nonzero (h : IsSiegel τ) (z) :
    ∃ χ : TChar g, θχ χ τ z ≠ 0 := by
  obtain ⟨b, hb⟩ := h.exists_theta_nonzero_left_zero z
  exact ⟨(0,b), by rwa [θχ_zero_first]⟩

lemma IsSiegel.exists_theta0_nonzero (h : IsSiegel τ) :
    ∃ χ : TChar g, θ₀ χ τ ≠ 0 :=
  h.exists_theta_nonzero 0

end OAI.NumberTheory.Transcendence.Exponential.Siegel
