module

public import OAI.NumberTheory.Langlands.Degree.Pay
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.MeasureTheory.Group.Convolution
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.Probability.Langlands.CallConvolution
import OAI.Probability.Langlands.Call

/-!
# Upside of tensor products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

open _root_.MeasureTheory

theorem callPayoff_conv_add_bound
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (s t : ℝ) :
    callPayoff (μ ∗ ν) (s + t) ≤
      ν.real Set.univ * callPayoff μ s + μ.real Set.univ * callPayoff ν t := by
  rw [callPayoff_conv hμ hν]
  have h := (integrable_hinge hν t).const_mul (μ.real Set.univ)
  refine (integral_mono (integrable_callPayoff_sub hμ hν (s+t))
    ((integrable_const (callPayoff μ s)).add h) (fun y => ?_)).trans ?_
  · change callPayoff μ (s+t-y) ≤ callPayoff μ s + μ.real Set.univ * max (y-t) 0
    rw [callPayoff, callPayoff, ← smul_eq_mul, ← integral_const,
      ← integral_add (integrable_hinge hμ s) (integrable_const _)]
    apply integral_mono (integrable_hinge hμ _) ((integrable_hinge hμ _).add (integrable_const _))
    intro x
    change max (x-(s+t-y)) 0 ≤ max (x-s) 0 + max (y-t) 0
    grind
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) h, integral_const, integral_const_mul]
    exact le_rfl

variable {L M N : Type*} [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
  {D : Degree L} {E : Degree M} {H : Degree N}

variable [CutOK L] [CutOK M] [CutOK N]

theorem Degree.upside_of_convolution
    (h : H.hn.law = D.hn.law ∗ E.hn.law) (s t : ℝ) :
    H.upside ⊥ ⊤ (s+t) ≤
      rk (⊤ : M) * D.upside ⊥ ⊤ s + rk (⊤ : L) * E.upside ⊥ ⊤ t := by
  simp only [upside_bot, capacity_top]
  rw [H.profit_eq_callPayoff, h]
  rw [neg_add, profit_eq_callPayoff, profit_eq_callPayoff]
  simpa only [Score.law_real_univ] using callPayoff_conv_add_bound D.hn_l1 E.hn_l1 (-s) (-t)

end OAI.NumberTheory.Langlands
