module
public import OAI.NumberTheory.RankCircuits.LT.Match.Adams
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Filter Topology Polynomial MeasureTheory
open Polynomial.Chebyshev

private lemma ae_small : ∀ᵐ x ∂measureT, |x| ≤ 1 :=
  (ae_restrict_mem (μ := volume.withDensity _) measurableSet_Ioc).mono fun _ hx ↦
    abs_le.mpr ⟨hx.1.le, hx.2⟩

private theorem controlled (L : Polynomial ℝ →ₗ[ℝ] ℂ)
    (hL : Summable (fun n : ℕ ↦ L (T ℝ n))) (P : Polynomial ℝ) :
    ‖L P‖ ≤ (∫ x, |P.eval x| ∂measureT) * ∑' n : ℕ, ‖L (T ℝ n)‖ := by
  obtain ⟨a,s,ha⟩ : ∃ (a : ℕ → ℝ) (s : Finset ℕ), (∑ n ∈ s, a n • T ℝ n) = P := by
    let B := (chebyshevTsequence ℝ).basis fun i ↦
      isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (Sequence.ne_zero _ _))
    use B.repr P, (B.repr P).support
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, B, Sequence.basis_eq_self]
      using! B.linearCombination_repr P
  let Z := ∫ x, |P.eval x| ∂measureT
  have ha' : ∀ n ∈ s, |a n| ≤ Z := by
    intro n hn
    let I (q : Polynomial ℝ) := ∫ x, q.eval x * (T ℝ n).eval x ∂measureT
    have hnn : 1 ≤ I (T ℝ n) := by
      unfold I
      rcases eq_or_ne n 0 with rfl | h
      · rw [Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        linarith [Real.two_le_pi]
      rw [integral_T_real_mul_self_measureT_of_ne_zero h]
      linarith [Real.two_le_pi]

    have hI : I P = a n * I (T ℝ n) := by
      calc
        _ = ∑ m ∈ s, a m * I (T ℝ m) := by
          unfold I
          rw [← ha]
          simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.sum_mul, mul_assoc,
            ← integral_const_mul]
          rw [integral_finsetSum]
          exact fun _ _ ↦ integrable_measureT (by fun_prop)
        _ = _ := by
          rw [Finset.sum_eq_single_of_mem n hn]
          intro m _ h
          unfold I
          rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne h, mul_zero]
    calc
      _ ≤ |I P| := by
        rw [hI, abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) (hnn.trans (le_abs_self _))
      _ ≤ Z := by
        unfold Z I
        apply abs_integral_le_integral_abs.trans
        refine integral_mono_ae (integrable_measureT (by fun_prop))
          (integrable_measureT (by fun_prop)) ?_
        filter_upwards [ae_small] with x hx
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_T_real_le_one _ hx)
  calc
    ‖L P‖ ≤ ∑ n ∈ s, Z * ‖L (T ℝ n)‖ := by
      rw [← ha, map_sum]
      refine norm_sum_le_of_le _ ?_
      intro n hn
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ha' n hn) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hL.norm.sum_le_tsum s (fun _ _ ↦ norm_nonneg _))
        (integral_nonneg (fun _ ↦ abs_nonneg _))

/-! Small boundedness helpers; inputs on arbitrary spectra. -/

variable {ι : Type*}

def Bdd {E : Type*} [Norm E] (f : ι → E) : Prop := ∃ M, ∀ i, ‖f i‖ ≤ M

lemma Bdd.comp {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : ι → E} (hf : Bdd f) {g : E → F} (hg : Continuous g) :
    Bdd (fun i ↦ g (f i)) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨L, fun i ↦ hL _ (by simpa using h i)⟩

lemma Bdd.const {E : Type*} [Norm E] (x : E) : Bdd (fun _ : ι ↦ x) := ⟨_, fun _ ↦ le_rfl⟩

lemma Bdd.mul {f g : ι → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun i ↦ f i * g i) := by
  obtain ⟨M,h⟩ := hf
  obtain ⟨N,t⟩ := hg
  exact ⟨M*N, fun i ↦ (norm_mul_le ..).trans (mul_le_mul (h i) (t i) (norm_nonneg _)
    ((norm_nonneg _).trans (h i)))⟩

lemma Bdd.summable {f g : ι → ℂ} (hf : Summable f) (hg : Bdd g) :
    Summable (fun i ↦ f i * g i) := by
  obtain ⟨M,h⟩ := hg
  exact (hf.norm.mul_right M).of_norm_bounded fun i ↦ (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

section
variable {w : ι → ℂ} {x : ι → ℝ} (hw : Summable w) (hx : Bdd x)

private def moment : ℝ[X] →ₗ[ℝ] ℂ where
  toFun p := ∑' i, w i * (p.eval (x i))
  map_add' p q := by
    simp only [eval_add, Complex.ofReal_add, mul_add]
    have h (p : ℝ[X]) := hx.comp (g := fun x ↦ Complex.ofReal (p.eval x)) (by fun_prop)
    exact (Bdd.summable hw (h p)).tsum_add (Bdd.summable hw (h q))
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring

open scoped Classical in
private theorem peel (h : Summable (fun n : ℕ ↦ moment hw hx (T ℝ n))) (a : ℝ) :
    (∑' i, if x i = a then w i else 0) = 0 := by
  -- A bounded real polynomial peaking at a on the spectra and [−1,1].
  obtain ⟨M,hM⟩ := (show Bdd x from hx)

  let b := max 1 M
  let r := b + |a|
  have hb : 1 ≤ b := le_max_left ..
  have hr : 0 < r := by unfold r; positivity
  let p : ℝ[X] := 1 - ((X - C a) * C (r⁻¹))^2
  have hp (y : ℝ) (hy : |y| ≤ b) : 0 ≤ p.eval y ∧ p.eval y ≤ 1 := by
    have d : |(y-a)/r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact (abs_sub ..).trans (add_le_add_left hy _)
    simpa [p, ← div_eq_mul_inv] using And.intro (sub_nonneg.mpr
      (show ((y-a)/r)^2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) d))
      (sub_le_self 1 (sq_nonneg ((y-a)/r)))
  have hone : p.eval a = 1 := by simp [p]
  have hlow (y : ℝ) (hy : |y| ≤ b) (hya : y ≠ a) :
      Tendsto (fun n : ℕ ↦ p.eval y ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (hp y hy).1
    simp [p, sq_pos_iff, sub_ne_zero.mpr hya, hr.ne']
  have hx' (i) : |x i| ≤ b := (hM i).trans (le_max_right ..)

  have hsmall : Tendsto (fun n : ℕ ↦ ∫ x, |(p^n).eval x| ∂measureT) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := measureT)
      (F := fun n x ↦ |(p^n).eval x|) (f := fun _ ↦ 0)
      (fun _ ↦ 1) (fun n ↦ (show Continuous _ from by fun_prop).aestronglyMeasurable)
      (integrable_measureT continuousOn_const)
      (fun n ↦ by
        filter_upwards [ae_small] with x hx
        rw [Real.norm_eq_abs, abs_abs, eval_pow, abs_pow, abs_of_nonneg (hp x (hx.trans hb)).1]
        exact pow_le_one₀ (hp _ (hx.trans hb)).1 (hp _ (hx.trans hb)).2)
      (by
        have h' : ∀ᵐ y ∂measureT, y ≠ a := by
          unfold measureT
          rw [ae_iff]
          simp only [not_not, ne_eq, Set.ofPred_eq_eq_singleton, measure_singleton]
        filter_upwards [ae_small, h'] with y hy hya
        simpa using (hlow y (hy.trans hb) hya).abs)
  have hlim : Tendsto (fun n : ℕ ↦ moment hw hx (p^n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ controlled _ h _)
    simpa using hsmall.mul_const (∑' n : ℕ, ‖moment hw hx (T ℝ n)‖)

  refine tendsto_nhds_unique ?_ hlim
  exact tendsto_tsum_of_dominated_convergence
    (f := fun n i ↦ w i * (p^n).eval (x i)) hw.norm
    (fun i ↦ by
      by_cases e : x i = a
      · simp [e, hone]
      · simpa [e] using ((hlow _ (hx' i) e).ofReal.const_mul (w i)))
    (.of_forall fun n i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, eval_pow, abs_pow,
        abs_of_nonneg (hp _ (hx' i)).1]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (hp _ (hx' i)).1 (hp _ (hx' i)).2))
end

private lemma geometric {f : ℕ → ℂ} {r : ℂ} (hr : ‖r‖ < 1)
    (h : ∀ᶠ n in atTop, f (n+2) = r * f n) : Summable f := by
  have H (i : ℕ) : Summable (fun n ↦ f (2*n+i)) := by
    apply summable_of_ratio_norm_eventually_le hr
    have h' : Tendsto (fun n ↦ 2*n+i) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by simp only [id]; omega)
      tendsto_id
    filter_upwards [h'.eventually h] with n hn
    rw [show 2*(n+1)+i=2*n+i+2 by omega, hn, norm_mul]
  exact Summable.even_add_odd (by simpa using H 0) (H 1)

/-- Samples on a channel. Plain power or high Adams difference. -/
inductive Shape
  | plain
  | diff (r : ℂ) (hr : ‖r‖ < 1)

def Shape.sample : Shape → ℕ → ℂ → ℂ
  | .plain, n, x => x^n
  | .diff r _, n, x => adams (n+2) x 1 - r * adams n x 1

/-- Which exponents suffice. Diff can have any threshold. -/
def Shape.family : Shape → (ℕ → Prop) → Prop
  | .plain, p => ∀ n, p n
  | .diff _ _, p => ∀ᶠ n in atTop, p n

@[fun_prop] theorem continuous_adamsOne (n : ℕ) :
    Continuous (fun x : ℂ ↦ adams n x 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp; fun_prop
  | one => simp; fun_prop
  | more n h h' => simp only [adams_add_two]; fun_prop

@[fun_prop] theorem Shape.continuous_sample (s : Shape) (n : ℕ) : Continuous (s.sample n) := by
  cases s <;> unfold Shape.sample <;> fun_prop

private theorem adams_eq (n : ℕ) (x : ℝ) :
    adams n (2*(x:ℂ)) 1 = 2 * Complex.ofReal ((T ℝ n).eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h h' =>
    rw [adams_add_two, h, h']
    push_cast
    rw [T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    ring

open scoped Classical in
theorem Shape.atom {s : Shape} {w x : ι → ℂ} (hw : Summable w)
    (hx : Bdd x) (hr : ∀ i, star (x i) = x i)
    (h : s.family fun n ↦ ∑' i, w i * s.sample n (x i) = 0) (a : ℂ) :
    (∑' i, if x i = a then w i else 0) = 0 := by
  by_cases ha : ∃ i, x i = a
  swap
  · simp [not_exists.mp ha]
  obtain ⟨j,rfl⟩ := ha
  let y i := (x i).re / 2
  have hy : Bdd y := hx.comp (g := fun z ↦ z.re/2) (by fun_prop)
  have hy' (i) : 2*(y i : ℂ) = x i := by
    simp [y, Complex.conj_eq_iff_re.mp (hr i)]
    ring
  have he (i) : x i = x j ↔ y i = y j := by rw [← hy', ← hy']; simp
  simp only [he]
  apply peel hw hy
  cases s with
  | plain =>
    have h' (P : ℝ[X]) : moment hw hy P = 0 := by
      induction P using Polynomial.induction_on' with
      | add P Q hp hq => rw [map_add, hp, hq, add_zero]
      | monomial n c =>
        change ∑' i, w i * Complex.ofReal ((monomial n c).eval (y i)) = 0
        have hn : ∑' i, w i * x i^n = 0 := h n
        rw [← mul_zero (Complex.ofReal c / 2^n), ← hn, ← tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [eval_monomial, ← hy', mul_pow]
        push_cast
        field_simp
    simp [h']
  | diff r hr =>
    apply geometric hr
    filter_upwards [show ∀ᶠ n in atTop, _ from h] with n hn
    let f k i := w i * Complex.ofReal ((T ℝ (k : ℕ)).eval (y i))
    have hf (k) : Summable (f k) := Bdd.summable hw
      (hy.comp (g := fun y ↦ Complex.ofReal ((T ℝ k).eval y)) (by fun_prop))
    change ∑' i, f (n+2) i = r * ∑' i, f n i
    apply sub_eq_zero.mp
    apply (mul_eq_zero_iff_left (by norm_num : (2 : ℂ) ≠ 0)).mp
    rw [← tsum_mul_left, ← (hf _).tsum_sub ((hf _).mul_left _), ← tsum_mul_left, ← hn]
    refine tsum_congr fun i ↦ ?_
    rw [Shape.sample, ← hy', adams_eq, adams_eq]
    dsimp [f]
    ring
