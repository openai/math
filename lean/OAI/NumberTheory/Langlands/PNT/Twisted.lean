module

public import OAI.NumberTheory.Langlands.PNT.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Sharp prime law for logarithmic weights, uniform in a vertical twist.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT

open Real Filter
open Complex (I)

noncomputable section

variable {ι : Type}

/-- Main term, before multiplying by the pole multiplicity. -/
def twistedMain (t X : ℝ) : ℂ :=
  Complex.exp ((1 + I * t) * Real.log X) / (1 + I * t)

def twistedError (t X : ℝ) : ℝ :=
  √X * (1 + Real.log X)^2 * (1 + Real.log (2 + |t|))

lemma one_le_twistedError (t : ℝ) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ twistedError t X :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hX)
      (one_le_pow₀ (by linarith [log_nonneg hX])))
    (by linarith [log_nonneg (by linarith [abs_nonneg t] : 1 ≤ 2 + |t|)])

/-- Uniform sharp prime law. -/
def HasTwistedPrimeLaw (S : Size ι) (w : ι → ℂ) (d : ℂ) : Prop :=
  ∃ C > 0, ∀ t X : ℝ, 1 ≤ X →
    ‖S.theta (fun i => w i * Complex.exp (I * t * S.L i)) X - d * twistedMain t X‖ ≤
      C * twistedError t X

namespace HasTwistedPrimeLaw

variable {S : Size ι} {w v : ι → ℂ} {d e : ℂ}

lemma zero (S : Size ι) : HasTwistedPrimeLaw S 0 0 := by
  refine ⟨1, zero_lt_one, fun t X hX => ?_⟩
  simpa [Size.theta] using (zero_le_one.trans (one_le_twistedError t hX))

lemma add (hw : HasTwistedPrimeLaw S w d) (hv : HasTwistedPrimeLaw S v e) :
    HasTwistedPrimeLaw S (w + v) (d + e) := by
  obtain ⟨A,hA,hw⟩ := hw
  obtain ⟨B,hB,hv⟩ := hv
  refine ⟨A+B, by positivity, fun t X hX => ?_⟩
  simp only [Size.theta, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add (hw t X hX) (hv t X hX))

lemma smul (hw : HasTwistedPrimeLaw S w d) (c : ℂ) :
    HasTwistedPrimeLaw S (c • w) (c * d) := by
  obtain ⟨A,hA,h⟩ := hw
  by_cases hc : c = 0
  · rw [hc,zero_smul,zero_mul]
    exact zero _
  refine ⟨‖c‖ * A, by positivity, fun t X hX => ?_⟩
  rw [mul_assoc, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h t X hX) (norm_nonneg c))
  rw [← norm_mul, mul_sub, Size.theta, Size.theta, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul_comm]
  exact le_rfl

lemma of_finite (S : Size ι) (h : w =ᶠ[cofinite] 0) : HasTwistedPrimeLaw S w 0 := by
  classical
  have hf : (Function.support w).Finite := h
  let C := ∑ i ∈ hf.toFinset, ‖S.L i‖ * ‖w i‖
  have c : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C+1, by positivity, fun t X hX => ?_⟩
  rw [zero_mul, sub_zero]
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_twistedError t hX)))
  rw [Size.theta, ← Finset.sum_subset
    (Finset.inter_subset_left (s₂ := hf.toFinset))]
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.inter_subset_right (s₁ := S.through X))
      (fun _ _ _ => by positivity))
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, norm_mul, Complex.norm_exp]
    simp
  · intro i hi him
    simp [hi] at him
    simp [him]

lemma congr (h : HasTwistedPrimeLaw S w d) (hv : w =ᶠ[cofinite] v) :
    HasTwistedPrimeLaw S v d := by
  have he : v - w =ᶠ[cofinite] 0 := hv.mono fun i hi => sub_eq_zero.mpr hi.symm
  simpa using (of_finite S he).add h

lemma sum {α : Type*} {u : α → ι → ℂ} {m : α → ℂ} {s : Finset α}
    (h : ∀ a ∈ s, HasTwistedPrimeLaw S (u a) (m a)) :
    HasTwistedPrimeLaw S (∑ a ∈ s, u a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero S
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma hasSharpPNT (h : HasTwistedPrimeLaw S w d) : HasSharpPNT S w d := by
  obtain ⟨C,c,h⟩ := h
  have h₂ : 0 ≤ Real.log 2 := log_nonneg (by norm_num)
  refine ⟨1, zero_lt_one, C * (1 + Real.log 2), by positivity, fun X hX => ?_⟩
  have ht := h 0 X hX
  have p : 0 < X := by linarith
  simp [twistedMain, twistedError, ← Complex.ofReal_exp, exp_log p] at ht
  rw [Complex.real_smul, mul_comm _ d]
  refine ht.trans (le_of_eq ?_)
  have hs : √X = X * Real.exp (-Real.log X / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos p]
    nth_rw 2 [← exp_log p]
    rw [← exp_add]
    congr 1
    ring
  rw [hs,Rate.decay]
  ring

end HasTwistedPrimeLaw

lemma twistedError_double (t : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    twistedError t (2*X) ≤ 8 * twistedError t X := by
  have h₂ : √(2:ℝ) ≤ 2 := (sqrt_le_iff).mpr (by norm_num)
  have l := log_nonneg hX
  have lt : 0 ≤ log (2 + |t|) := log_nonneg (by linarith [abs_nonneg t])
  have lt' : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold twistedError
  rw [sqrt_mul (by norm_num), log_mul (by norm_num) (by linarith)]
  have e : 1 + (log 2 + log X) ≤ 2 * (1 + log X) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * √X * (2 * (1 + log X))^2 * (1 + log (2 + |t|)) := by gcongr
    _ = _ := by ring

lemma hasDerivAt_twistedMain (t : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (twistedMain t) (Complex.exp (I * t * Real.log X)) X := by
  convert! (((hasDerivAt_log hX.ne').ofReal_comp.const_mul
    (1 + I * t)).cexp.div_const (1 + I * t)) using 1
  have h : (1 + I * t) ≠ 0 := by
    intro e
    simpa using congrArg Complex.re e
  rw [add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp, exp_log hX,
    Complex.ofReal_inv]
  have hx : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp

lemma twistedMain_sub (t : ℝ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    twistedMain t Y - twistedMain t X =
      ∫ x in X..Y, Complex.exp (I * t * Real.log x) := by
  have h (x : ℝ) (hx : x ∈ Set.uIcc X Y) : 0 < x :=
    lt_of_lt_of_le (lt_min hX hY) hx.1
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
    hasDerivAt_twistedMain t (h x hx))
  apply ContinuousOn.intervalIntegrable
  fun_prop (disch := exact fun x hx => (h x hx).ne')

lemma HasTwistedPrimeLaw.dyadic {S : Size ι} {w : ι → ℂ} {d : ℂ}
    (h : HasTwistedPrimeLaw S w d) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X → ∀ t : ℝ,
      ‖(∑ i ∈ (S.through (2*X)).filter (fun i => X < S.q i),
          S.L i • (w i * Complex.exp (I * t * S.L i)))
        - d * (∫ x in X..2*X, Complex.exp (I * t * Real.log x))‖ ≤ C * twistedError t X := by
  classical
  obtain ⟨C,c,h⟩ := h
  refine ⟨C * 9, by positivity, fun X hX t => ?_⟩
  have f : (S.through (2*X)).filter (fun i => X < S.q i) =
      (S.through (2*X)) \ (S.through X) := by ext; simp
  rw [f, Finset.sum_sdiff_eq_sub (S.through_mono (by linarith)),
    ← twistedMain_sub t (by linarith) (by linarith), mul_sub, sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ((add_le_add (h t _ (by linarith)) (h t X hX)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (twistedError_double t hX) c.le]

end

end OAI.NumberTheory.Langlands.PNT
