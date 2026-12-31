module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayAPI

/-!
# Sharing the joint argument across two error grades
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint


open PNT Filter Frequency

variable {V : Type} {g : ErrorGrade} {S : Size V} {w v : V → ℂ} {d e : ℂ}

def GradedLaw (g : ErrorGrade) :
    Size V → (V → ℂ) → ℂ → Prop :=
  match g with
  | .poly => Law
  | .two => HasTwistedPrimeLaw

namespace GradedLaw

theorem zero (g) (S : Size V) : GradedLaw g S 0 0 := by
  cases g
  · exact Law.zero S
  · exact HasTwistedPrimeLaw.zero S

theorem add (h : GradedLaw g S w d) (k : GradedLaw g S v e) :
    GradedLaw g S (w+v) (d+e) := by
  cases g
  · exact Law.add h k
  · exact HasTwistedPrimeLaw.add h k

theorem congr (h : GradedLaw g S w d) (k : w =ᶠ[cofinite] v) :
    GradedLaw g S v d := by
  cases g
  · exact Law.congr h k
  · exact HasTwistedPrimeLaw.congr h k

theorem smul (h : GradedLaw g S w d) (c : ℂ) :
    GradedLaw g S (c • w) (c*d) := by
  cases g
  · obtain ⟨C, A, hc, h⟩ := h
    refine ⟨‖c‖ * C, A, by positivity, fun t X hX => ?_⟩
    rw [mul_assoc, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h t X hX) (norm_nonneg c))
    rw [← norm_mul, mul_sub, Size.theta, Size.theta, Finset.mul_sum]
    simp [twist, mul_assoc, mul_left_comm]
  · exact HasTwistedPrimeLaw.smul h c

theorem sum {I : Type} {u : I → V → ℂ} {m : I → ℂ} {s : Finset I}
    (h : ∀ a ∈ s, GradedLaw g S (u a) (m a)) :
    GradedLaw g S (∑ a ∈ s, u a) (∑ a ∈ s, m a) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using zero g S
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private theorem shift (C : ℝ) (hc : 0 ≤ C) (A : ℕ)
    (h : ∀ t X : ℝ, 1 ≤ X →
      ‖S.theta (twist S w t) X - d * twistedMain t X‖ ≤ C * envelope A t X) :
    ∃ C' > 0, ∀ t X : ℝ, 1 ≤ X →
      ‖S.theta (twist S w t) X
        - (∫ y in (1 : ℝ)..X, Complex.exp (Complex.I * t * Real.log y)) * d‖ ≤
          C' * envelope A t X := by
  refine ⟨C + (1 + ‖d‖), by positivity, fun t X hX => ?_⟩
  rw [← twistedMain_sub t zero_lt_one (zero_lt_one.trans_le hX), mul_comm _ d, mul_sub,
      sub_sub_eq_add_sub, add_sub_right_comm, add_mul]
  refine (norm_add_le ..).trans (add_le_add (h t X hX) ?_)
  rw [norm_mul]
  have he : 1 ≤ envelope A t X :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hX)
        (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hX))))
      (le_add_of_nonneg_right (Real.log_nonneg (by linarith [abs_nonneg t])))
  refine mul_le_mul (by linarith) (le_trans ?_ he) (norm_nonneg _) (by positivity)
  have ht : 1 ≤ ‖1 + Complex.I * t‖ := by simpa using Complex.re_le_norm (1 + Complex.I * t)
  simpa [twistedMain] using inv_le_one_of_one_le₀ ht

theorem interval_estimate (h : GradedLaw g S w d) :
    g.quantifier fun E => ∃ C > 0, ∀ t X : ℝ, 1 ≤ X →
      ‖S.theta (twist S w t) X
        - (∫ y in (1 : ℝ)..X, Complex.exp (Complex.I * t * Real.log y)) * d‖ ≤
          C * E t X := by
  cases g
  · obtain ⟨C, A, hc, h⟩ := h
    exact ⟨A, shift _ hc A h⟩
  · obtain ⟨C, hc, h⟩ := h
    exact shift _ hc.le 2 h

end GradedLaw

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
