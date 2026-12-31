module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith
import OAI.Optimization.Langlands.Lex

/-!
# Pareto-extreme maxima
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Optimization.Langlands

open Set

variable {X : Type*}

/-- A point cannot be dominated by an average unless both points
(up to zero weight) are that point. We only need binary averages.
Weights need not be normalized. -/
structure IsPeak (K : Set (X → ℝ)) (p : X → ℝ) : Prop where
  mem : p ∈ K
  eq_of_avg {q r : X → ℝ} (hq : q ∈ K) (hr : r ∈ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, (a+b) * p x ≤ a * q x + b * r x) :
    ∀ x, a * q x = a * p x ∧ b * r x = b * p x

variable {K : Set (X → ℝ)} {p : X → ℝ}

theorem IsPeak.of_max (h : IsGreatest K p) : IsPeak K p := by
  refine ⟨h.1, ?_⟩
  intro q r hq hr a b ha hb hi x
  constructor <;>
    linarith only [hi x, mul_le_mul_of_nonneg_left (h.2 hq x) ha,
      mul_le_mul_of_nonneg_left (h.2 hr x) hb]

theorem IsPeak.of_lex {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (x : ι → X) (hx : Function.Surjective x) (hp : p ∈ K)
    (h : ∀ q ∈ K, ∀ i, (∀ j < i, p (x j) = q (x j)) → q (x i) ≤ p (x i)) :
    IsPeak K p := by
  refine ⟨hp, ?_⟩
  intro q r hq hr a b ha hb hw t
  obtain ⟨i,rfl⟩ := hx t
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have step (s : X → ℝ) (hs : s ∈ K) {c : ℝ} (hc : 0 ≤ c)
        (e : ∀ j < i, c * s (x j) = c * p (x j)) : c * s (x i) ≤ c * p (x i) := by
      by_cases z : c = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_left (h s hs i (fun j lt => mul_left_cancel₀ z (e j lt).symm)) hc
    have A := step q hq ha (fun j hj => (ih j hj).1)
    have B := step r hr hb (fun j hj => (ih j hj).2)
    constructor <;> linarith only [A, B, hw (x i)]

/-- Peak also maximizing any one selected coordinate. -/
theorem exists_peak_max (hK : IsCompact K) (hn : K.Nonempty) (x₀ : X) :
    ∃ p, IsPeak K p ∧ ∀ q ∈ K, q x₀ ≤ p x₀ := by
  let : LinearOrder X := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT X := WellOrderingRel.isWellOrder.wf
  let x : WithBot X → X := WithBot.unbotD x₀
  obtain ⟨p,hp,h⟩ := exists_lex_max hK hn (fun i q => q (x i))
    (fun i => (continuous_apply (x i)).continuousOn.upperSemicontinuousOn)
  have sur : Function.Surjective x := fun z => ⟨(z : WithBot X), rfl⟩
  exact ⟨p, IsPeak.of_lex x sur hp h, fun q hq => h q hq ⊥ (by simp)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
