module

public import OAI.NumberTheory.Langlands.Degree.PairTensorLaw
public import OAI.NumberTheory.Langlands.DegreeTensorDefs
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-! Conversion: paired tensor law to reverse grid. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Filter MeasureTheory
open scoped _root_.Topology

variable {L M N : Type}
variable [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M]
variable [CompleteLattice N] [Ranked N] [CutOK N]


variable {D : Degree L} {E : Degree M} {H : Degree N} {P : IndepPair L M N}
variable (h : Degree.PairTensorLaw D E H P)
include h

lemma left_lower : P.LeftLower D E H := by
  intro a ha
  set d := (D a).toReal
  rw [← EReal.coe_toReal (D.ne_top _) ha, ← E.coe_total, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_add]
  refine ge_of_tendsto (H.tendsto_capacity_sub _) (Eventually.of_forall fun v => ?_)
  rw [EReal.coe_le_coe_iff, le_sub_iff_add_le, h.left.capacity, P.rk_left]
  have hi : Integrable id E.hn.law := E.hn_l1
  have lo (x : ℝ) : d + (v+x) * rk a ≤ D.capacity a (v+x) :=
    D.le_capacity _ le_rfl (EReal.coe_toReal (D.ne_top _) ha).le
  refine le_trans ?_ (integral_mono ((integrable_const d).add
    (((integrable_const v).add hi).mul_const (rk a))) (D.integrable_capacity a v hi) lo)
  rw [integral_add' (integrable_const d) (((integrable_const v).add hi).mul_const (rk a)),
    integral_mul_const, integral_add' (integrable_const v) hi]
  have ht : ∫ x, id x ∂E.hn.law = E.total := E.mean_hn
  rw [ht]
  simp only [integral_const, smul_eq_mul, Score.law_real_univ, d]
  exact le_of_eq (by ring)

lemma pair_reverse : P.Reverse D E H where
  left := left_lower h
  right := left_lower h.swap
  upper J K _ _ t := by
    rw [IndepPair.cylinders, CutTilt.degree_append, ← add_assoc, Degree.profit_eq_callPayoff,
      ((h.bonus_left J).bonus_right K).conv]


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
