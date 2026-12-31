module

public import OAI.NumberTheory.Langlands.PNT.Twisted

/-!
Log-power bounds for the sharp prime sum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Real Filter PNT
open Complex (I)

def envelope (n : ℕ) (t X : ℝ) : ℝ :=
  √X * (1 + log X)^n * (1 + log (2 + |t|))

variable {ι : Type}

def twist (S : Size ι) (w : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  w i * Complex.exp (I * t * S.L i)

def between (S : Size ι) (X : ℝ) : Finset ι :=
  (S.through (2*X)).filter (fun i => X < S.q i)

/-- Cumulative prime law uniform in frequency. -/
def Law (S : Size ι) (w : ι → ℂ) (d : ℂ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ t X : ℝ, 1 ≤ X →
    ‖S.theta (twist S w t) X - d * twistedMain t X‖ ≤ C * envelope n t X

/-- Dyadic prime law uniform in frequency. -/
def Dyadic (S : Size ι) (w : ι → ℂ) (d : ℂ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ t X : ℝ, 1 ≤ X →
    ‖(∑ i ∈ between S X, S.L i • twist S w t i)
        - d * (∫ y in X..2*X, Complex.exp (I * t * Real.log y))‖ ≤
      C * envelope n t X

variable {X : ℝ}

private lemma freq_log (t : ℝ) : 0 ≤ log (2 + |t|) :=
  log_nonneg (by linarith [abs_nonneg t])

lemma envelope_nonneg (n : ℕ) (t : ℝ) (hX : 1 ≤ X) : 0 ≤ envelope n t X := by
  have := freq_log t
  have := log_nonneg hX
  unfold envelope
  positivity

lemma envelope_mono {m n : ℕ} (t : ℝ) (h : m ≤ n) (hX : 1 ≤ X) :
    envelope m t X ≤ envelope n t X := by
  have := freq_log t
  have : 1 ≤ 1 + log X := by linarith [log_nonneg hX]
  unfold envelope
  gcongr

lemma envelope_double (n : ℕ) (t : ℝ) (hX : 1 ≤ X) :
    (4/3) * envelope n t X ≤ envelope n t (2*X) ∧
    envelope n t (2*X) ≤ (2 * 2^n) * envelope n t X := by
  unfold envelope
  rw [sqrt_mul (by norm_num), log_mul (by norm_num) (by linarith)]
  have := freq_log t
  have := log_nonneg hX
  have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  constructor
  · rw [← mul_assoc, ← mul_assoc]
    gcongr
    · apply le_sqrt_of_sq_le
      norm_num
    linarith
  · calc
      _ ≤ 2 * √X * (2 * (1 + log X))^n * (1 + log (2 + |t|)) := by
        gcongr
        · apply (sqrt_le_iff).mpr; norm_num
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
      _ = _ := by rw [mul_pow]; ring

variable {S : Size ι} {w v : ι → ℂ} {d e : ℂ}

lemma Law.of_strong (h : HasTwistedPrimeLaw S w d) : Law S w d := by
  obtain ⟨C, hc, h⟩ := h
  exact ⟨C, 2, hc.le, h⟩

lemma Law.zero (S : Size ι) : Law S 0 0 :=
  .of_strong (HasTwistedPrimeLaw.zero _)

lemma Law.add (h : Law S w d) (h' : Law S v e) : Law S (w + v) (d + e) := by
  obtain ⟨C, m, hc, h⟩ := h
  obtain ⟨D, n, hd, h'⟩ := h'
  refine ⟨C + D, max m n, by positivity, fun t X hX => ?_⟩
  simp only [Size.theta, twist, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  refine (add_le_add (h t X hX) (h' t X hX)).trans ?_
  gcongr
  · exact envelope_mono t (le_max_left ..) hX
  · exact envelope_mono t (le_max_right ..) hX

lemma Law.congr (h : Law S w d) (hw : w =ᶠ[cofinite] v) : Law S v d := by
  have he : v - w =ᶠ[cofinite] 0 := hw.mono fun _ hx => sub_eq_zero.mpr hx.symm
  simpa using (Law.of_strong (HasTwistedPrimeLaw.of_finite S he)).add h

lemma sum_between (S : Size ι) (f : ι → ℂ) (hX : 1 ≤ X) :
    ∑ i ∈ between S X, S.L i • f i = S.theta f (2*X) - S.theta f X := by
  classical
  have : between S X = S.through (2*X) \ S.through X := by ext; simp [between]
  rw [this, Finset.sum_sdiff_eq_sub (S.through_mono (by linarith))]
  rfl

lemma Law.dyadic (h : Law S w d) : Dyadic S w d := by
  obtain ⟨C, n, hc, h⟩ := h
  refine ⟨C * (2 * 2^n) + C, n, by positivity, fun t X hX => ?_⟩
  rw [sum_between _ _ hX, ← twistedMain_sub t (by linarith) (by linarith),
    mul_sub, sub_sub_sub_comm, add_mul, mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ((h t _ (by linarith)).trans ?_) (h t X hX))
  exact mul_le_mul_of_nonneg_left (envelope_double n t hX).2 hc

lemma Dyadic.law_zero (h : Dyadic S w 0) : Law S w 0 := by
  obtain ⟨C, n, hc, h⟩ := h
  refine ⟨3 * C, n, by positivity, fun t X hX => ?_⟩
  rw [zero_mul, sub_zero]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ) < 2)
  induction k generalizing X with
  | zero => rw [pow_zero] at hk; linarith
  | succ k ih =>
    rcases lt_or_ge X 2 with hx | hx
    · unfold Size.theta
      rw [Finset.sum_eq_zero, norm_zero]
      · exact mul_nonneg (by positivity) (envelope_nonneg n t hX)
      intro i hi
      have : (2 : ℝ) ≤ S.q i := by exact_mod_cast S.two_le i
      linarith [S.mem_through.mp hi]
    obtain ⟨Y, rfl⟩ : ∃ Y, X = 2 * Y := ⟨X/2, by ring⟩
    have hY : 1 ≤ Y := by linarith
    rw [pow_succ] at hk
    have h1 := ih Y hY (by linarith)
    have h2 := h t Y hY
    rw [sum_between _ _ hY, zero_mul, sub_zero] at h2
    apply (norm_le_norm_sub_add _ _).trans
    refine (add_le_add h2 h1).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (envelope_double n t hY).1 hc]

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
