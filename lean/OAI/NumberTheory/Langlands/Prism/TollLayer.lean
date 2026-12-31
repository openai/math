module

public import OAI.NumberTheory.Langlands.Prism.LossRebase
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.ScoreBounds

import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Toll integral for a bounded score at any reference

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open MeasureTheory _root_.Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {o : X}
    [MetricSpace X] [BTMetric X] [CompleteSpace X]
    (R : Prism L o)
attribute [local instance] BTMetric.rankCC BT.cat

lemma toll_bound_norm (z : X) (u : L) :
    ‖R.toll z u‖ ≤ dist o z * √(rk (⊤ : L)) := by
  have hf := (Score.bounded_ind u).l2
  rw [Real.norm_eq_abs,toll,R.J_eq_neg_busemann hf,abs_neg]
  refine (Tits.abs_busemann _ o z).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  rw [← Real.sqrt_sq dist_nonneg, R.rayEnd_speed hf, Score.d2_zero_sq,
    Score.ind_pair_ind]
  exact Real.sqrt_le_sqrt (rk_mono le_top)

variable {F : Score L} {T : ℝ}

private lemma toll_layer_bounded (hf : F.InRange 0 T)
    {z : X} {a b : ℝ} (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    IntegrableOn (fun t => R.toll z (F.ge t)) (Set.Ioc 0 T) ∧
    R.J F z = ∫ t in Set.Ioc 0 T, R.toll z (F.ge t) := by
  rw [← integrable_indicator_iff measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  have e :
      (Set.Ioc 0 T).indicator (fun t => R.toll z (F.ge t)) =
      fun t => R.fee z a b (F.ge t) - if t ≤ 0 then R.fee z a b ⊤ else 0 := by
    funext t
    by_cases ht : t ≤ 0
    · simp [Set.indicator,ht,ht.not_gt,hf.ge_eq_top ht]
    by_cases ht' : t ≤ T
    · simp [Set.indicator,ht,not_le.mp ht,ht',toll,R.J_ind hab ha hb]
    · simp [Set.indicator,ht,ht', hf.ge_eq_bot (not_le.mp ht'), R.fee_bot ha]
  rw [e]
  exact (R.hasRay hf.l2).by_layer hf.l2.l1 hab ha hb

theorem toll_layer (hf : F.InRange 0 T) (z : X) :
    IntegrableOn (fun t => R.toll z (F.ge t)) (Set.Ioc 0 T) ∧
    R.J F z = ∫ t in Set.Ioc 0 T, R.toll z (F.ge t) := by
  let zn (n : ℕ) := chop o z (n : ℝ)
  let μ := volume.restrict (Set.Ioc 0 T)
  have hz : Tendsto zn atTop (𝓝 z) :=
    (tendsto_chop o z).comp tendsto_natCast_atTop_atTop
  have h (n : ℕ) :=
    R.toll_layer_bounded hf (neg_le_self (Nat.cast_nonneg n)) (le_chop o z n)
      (chop_le o z (Nat.cast_nonneg n))
  have i (n) : AEStronglyMeasurable (fun t => R.toll (zn n) (F.ge t)) μ :=
    (h n).1.aestronglyMeasurable
  have ht : ∀ᵐ t ∂μ, Tendsto (fun n => R.toll (zn n) (F.ge t)) atTop (𝓝 (R.toll z (F.ge t))) :=
    .of_forall fun _ => ((R.continuous_toll _).tendsto z).comp hz
  refine ⟨(integrable_const _).mono' (aestronglyMeasurable_of_tendsto_ae atTop i ht)
    (.of_forall fun _ => R.toll_bound_norm ..), ?_⟩
  have hj : Tendsto (fun n => ∫ t, R.toll (zn n) (F.ge t) ∂μ) atTop (𝓝 (R.J F z)) :=
    (((R.continuous_J_right hf.l2).tendsto z).comp hz).congr fun n => (h n).2
  apply tendsto_nhds_unique hj
  obtain ⟨d,hd⟩ := (tendsto_const_nhds (x := o) |>.dist hz).bddAbove_range
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => d * √(rk (⊤ : L))) (.of_forall i) (.of_forall fun n => .of_forall fun _ => ?_)
    (integrable_const _) ht
  exact (R.toll_bound_norm ..).trans (mul_le_mul_of_nonneg_right (hd ⟨n,rfl⟩)
    (Real.sqrt_nonneg _))

end OAI.NumberTheory.Langlands.Prism
