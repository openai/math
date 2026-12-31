module

public import OAI.NumberTheory.Langlands.Score.PairLayer
public import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Nonnegative score integration. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Score
open MeasureTheory

variable {L : Type*} [CompleteLattice L] {F : Score L} {a z : ℝ}

lemma confined (h : ∀ t, t ≤ a → F.ge t = ⊤) (k : ∀ t, z < t → F.ge t = ⊥) :
    F.InRange a z := by
  constructor
  · intro t
    by_cases p : t ≤ a
    · rw [h t p]; exact le_top
    · simp [p]
  · intro t
    by_cases p : t ≤ z
    · simp [p]
    · rw [k t (not_le.mp p)]; exact bot_le

variable [Ranked L] [CutOK L]

lemma InRange.pair_cut (h : F.InRange 0 z) (p : 0 ≤ z) (x : L) :
    F.pair (.ind x) = ∫ t in 0..z, rk (x ⊓ F.ge t) := by
  rw [(pair_ind_by_layer h.l2.l1 x).2, intervalIntegral.integral_of_le p,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [Set.indicator,Set.mem_Ioc]
  rcases le_or_gt t 0 with k|k
  · simp [k, h.ge_eq_top k, not_lt.mpr k]
  by_cases u : t ≤ z
  · simp [k,k.not_ge,u]
  · simp [k.not_ge,u,h.ge_eq_bot (not_le.mp u)]

lemma InRange.area (h : F.InRange 0 z) (p : 0 ≤ z) :
    F.mean = ∫ t in 0..z, rk (F.ge t) := by simpa using h.pair_cut p ⊤

lemma Bounded.move_mean (h : F.Bounded) (t) : (F.addConst t).mean = F.mean + t*rk (⊤ : L) := by
  rw [addConst_eq_add, mean_add h.l2.l1 (bounded_constant t).l2.l1, mean_constant,mul_comm]

end OAI.NumberTheory.Langlands.Score
