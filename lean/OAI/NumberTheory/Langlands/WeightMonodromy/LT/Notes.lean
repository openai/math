module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Windows
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Smooth.SmoothAPI
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam

/-! Statement-side checks for LT results. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))

omit [NumberField F] in
theorem width_finite : FiniteDimensional (QpBar p) (translateSpan X.char) :=
  X.finiteTranslates_char

/-- The unramified test in `Detection` always applies over sufficiently large rational primes. -/
theorem applies (h : X.FinitelyRamified) :
    ∀ᶠ q in cofinite, ∀ w : FinPlace F, w.p = q → w.absRamIdx = 1 ∧ X.UnramifiedAt w := by
  rw [eventually_cofinite]
  have h' : ∀ᶠ w : FinPlace F in cofinite, w.absRamIdx = 1 ∧ X.UnramifiedAt w := by
    filter_upwards [FinPlace.eventually_ramIdx ℚ F, h] with w hw h
    rw [← FinPlace.ramIdx_rat]; exact ⟨hw, h⟩
  rw [eventually_cofinite] at h'
  refine (h'.image FinPlace.p).subset ?_
  intro q hq
  obtain ⟨w,h⟩ := not_forall.mp hq
  exact ⟨w, (Classical.not_imp.mp h).2, (Classical.not_imp.mp h).1⟩

/-- Test sums in `Smooth` have finite support, including after arbitrary assignments
of exceptional small-prime values. -/
theorem sum_support {φ : ℝ → ℂ} {R t : ℝ} (ht : 0 < t)
    (hf : Function.support φ ⊆ Set.Icc (-R) R)
    (a : FinPlace ℚ → ℂ) :
    (Function.support fun v => a v * φ (Real.log (v.q / t))).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp R * t)
  have late := FinPlace.tendsto_q_cofinite (F := ℚ) |>.eventually (eventually_ge_atTop n)
  rw [eventually_cofinite] at late
  refine late.subset fun v hv (h : n ≤ v.q) => ?_
  have hp : (0:ℝ) < v.q := by exact_mod_cast (zero_lt_one.trans v.one_lt_q)
  have hr := (hf (right_ne_zero_of_mul hv)).2
  have hq := (div_le_iff₀ ht).mp ((Real.log_le_iff_le_exp (div_pos hp ht)).mp hr)
  exact not_lt_of_ge (Nat.cast_le.mpr h) (lt_of_le_of_lt hq hn)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
