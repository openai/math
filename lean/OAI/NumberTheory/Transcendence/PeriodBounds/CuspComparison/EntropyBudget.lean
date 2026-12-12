module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Budget
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PlaneEntropy

/-! # Node entropy bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane
open scoped OAI.NumberTheory.Transcendence.Schanuel

open scoped Classical

variable {X : Type} {k C : ℝ}

lemma ink_nonneg (n) : 0 ≤ ink n := sq_nonneg _

lemma budget_entropy {j : Circle → X → Plane ℤ} (hk : 1 ≤ k)
    (ms : ∀ i, Budget (fun ζ => ink (j ζ i)) (C*k)) (p : Law X) :
    Budget (fun ζ => p.H (j ζ)) (Real.log k + 8 + 2*C) := by
  rw [show 2*C = 2/k*(C*k) by field_simp]
  exact ((Budget.const _).add ((Budget.avg p ms).mul (by positivity))).mono
    fun _ => plane_entropy p _ hk

variable [Finite X] {j : Circle → X → Plane ℤ}

lemma sum_mass (mj : Measurable j) (p : Law X) {c : Plane ℤ → ℝ} (hc : ∀ n, 0 ≤ c n)
    {b : ℝ} (h : ∀ i, Budget (fun ζ => c (j ζ i)) b) (s : Finset (Plane ℤ)) :
    (∑ n ∈ s, mass p j n * c n) ≤ b := by
  let f ζ n := p.prob (fun i => j ζ i = n)
  have hi (n) : Integrable (fun ζ => f ζ n) circleMeasure :=
    ((Budget.const 1).mono fun _ => p.prob_le_one _).integrable
      (fun _ => p.prob_nonneg _)
      ((measurable_of_countable (fun g : X → Plane ℤ => p.prob (fun i => g i = n))).comp mj).aestronglyMeasurable
  unfold mass
  simp_rw [← integral_mul_const]
  have hh (n) := (hi n).mul_const (c n)
  rw [← integral_finsetSum _ (fun n _ => hh n)]
  apply Budget.le _ (integrable_finsetSum _ (fun n _ => hh n))
  refine (Budget.avg p h).mono fun ζ => ?_
  unfold f
  simp_rw [Law.prob_eq, ← Law.avg_mul_const]
  rw [← Law.avg_sum]
  refine Law.avg_mono _ fun i _ => ?_
  simp [ite_mul]
  split
  · exact le_rfl
  · exact hc _

lemma brief (mj : Measurable j) (hk : 1 ≤ k)
    (ms : ∀ i, Budget (fun ζ => ink (j ζ i)) (C*k))
    {E : ℝ} (e : 9 + 2*C ≤ E) :
    Brief j k E := by
  have s (p : Law X) := entropy_sub
    (show ∀ n, 0 ≤ mass p j n from fun n => integral_nonneg fun _ => p.prob_nonneg _)
    (fun s => by simpa using sum_mass mj p (fun _ => zero_le_one) (fun _ => Budget.const 1) s)
    (sum_mass mj p ink_nonneg ms) hk
  have i (p : Law X) := (budget_entropy hk ms p).integrable
    (fun _ => p.H_nonneg _) ((measurable_of_countable p.H).comp mj).aestronglyMeasurable
  exact
    ⟨fun p => (s p).1, fun p => (s p).2.trans (by linarith),
      i, fun p => ((budget_entropy hk ms p).le (i p)).trans (by linarith)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
