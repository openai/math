module

public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.Probability.Langlands.Call

/-!
# The degree associated to a flag

Via pairing with cuts.
-/

public section

open MeasureTheory Filter Topology

namespace OAI.NumberTheory.Langlands.Score

open Probability.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {F : Score L} (hF : F.L1)
include hF

omit hF in
private theorem slice_bounds {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : Integrable id ν) (h : μ ≤ ν) (t : ℝ) :
    (∫ x, x ∂μ) - t * μ.real Set.univ ≤ callPayoff ν t ∧
    -(∫ x, x ∂μ) - t * μ.real Set.univ ≤ callPayoff (ν.map Neg.neg) t := by
  have mono {f : ℝ → ℝ} (hf : Integrable f ν) :
      (∫ x, f x ∂μ) - t * μ.real Set.univ ≤ ∫ x, max (f x - t) 0 ∂ν := by
    have hsub := hf.sub (integrable_const t)
    have hmax := hsub.sup (integrable_const 0)
    calc
      _ = ∫ x, f x - t ∂μ := by
        rw [integral_sub (hf.mono_measure h) (integrable_const _), integral_const,
          smul_eq_mul, mul_comm]
      _ ≤ ∫ x, max (f x - t) 0 ∂μ :=
        integral_mono (hsub.mono_measure h) (hmax.mono_measure h) fun _ => le_max_left ..
      _ ≤ _ := integral_mono_measure h (.of_forall fun _ => le_max_right ..) hmax
  refine ⟨mono hν, ?_⟩
  rw [callPayoff_map measurable_neg.aemeasurable, ← integral_neg]
  exact mono hν.neg

theorem pair_ind_sub_le_call (x : L) (t : ℝ) :
    F.pair (ind x) - t * rk x ≤ callPayoff F.law t := by
  rw [pair_ind, ← F.cutLaw_real_univ x]
  exact (slice_bounds hF (F.cutLaw_le x) t).1

theorem abs_pair_ind_sub_le (x y : L) (t : ℝ) :
    |F.pair (ind x) - F.pair (ind y)| ≤
      t * rdist x y + (callPayoff F.law t + callPayoff (F.law.map Neg.neg) t) := by
  let z := x ⊓ y
  have hdist : rdist x y = (rk x - rk z) + (rk y - rk z) := by
    rw [rdist, gap, gap]
    simp [inf_comm y x, z]
  have both {a} (ha : z ≤ a) :
      F.pair (ind a) - F.pair (ind z) - t * (rk a - rk z) ≤ callPayoff F.law t ∧
      -(F.pair (ind a) - F.pair (ind z)) - t * (rk a - rk z) ≤
        callPayoff (F.law.map Neg.neg) t := by
    rw [← mean_slice hF ha]
    simpa [RankIcc.rk_eq, mean] using slice_bounds hF (F.law_slice_le ha) t
  rw [abs_sub_le_iff, hdist, mul_add]
  obtain ⟨hx,hx'⟩ := both (a := x) inf_le_left
  obtain ⟨hy,hy'⟩ := both (a := y) inf_le_right
  constructor <;> linarith

theorem uniformContinuous_pair_ind [MetricSpace L] [RankMetric L] :
    UniformContinuous fun x => F.pair (ind x) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have h := (tendsto_callPayoff_atTop hF).add
    (tendsto_callPayoff_atTop (integrable_id_map_neg hF))
  rw [add_zero] at h
  obtain ⟨t,ht,hb⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (h.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨ε / 2 / t, by positivity, fun {x y} hxy => ?_⟩
  rw [dist_eq_rdist, lt_div_iff₀' ht] at hxy
  rw [Real.dist_eq]
  refine (abs_pair_ind_sub_le hF x y t).trans_lt ?_
  exact (add_lt_add hxy hb).trans_eq (add_halves _)

theorem supermodular_pair_ind : Supermodular fun x => F.pair (ind x) := by
  intro x y
  have L := pair_ind_by_layer hF
  dsimp only at L ⊢
  rw [(L x).2, (L y).2, (L _).2, (L _).2,
    ← integral_add (L x).1 (L y).1, ← integral_add (L _).1 (L _).1]
  refine integral_mono ((L x).1.add (L y).1) ((L _).1.add (L _).1) fun t => ?_
  have h := supermodular_rk_inf (F.ge t) x y
  dsimp only [Pi.add_apply] at h ⊢
  split <;> linarith [rk_sup_add_rk_inf x y]

theorem degree_apply (x : L) : F.degree x = ↑(F.pair (ind x)) := by
  refine degree_apply_of_exists ⟨{
    toFun y := ↑(F.pair (ind y))
    bot := by simp
    top_ne_bot := EReal.coe_ne_bot _
    bounded := ⟨callPayoff F.law 0, fun y =>
      EReal.coe_le_coe_iff.mpr (by simpa using pair_ind_sub_le_call hF y 0)⟩
    supermod := fun a b => by
      dsimp only
      rw [← EReal.coe_add, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (supermodular_pair_ind hF a b)
    usc := by
      let := Ranked.metricSpace L
      exact (continuous_coe_real_ereal.comp
        (uniformContinuous_pair_ind hF).continuous).upperSemicontinuous
    },fun _ => rfl⟩ _

theorem degree_total : F.degree.total = F.mean :=
  EReal.coe_eq_coe_iff.mp (by simp [degree_apply hF])

theorem pair_ind_ge (t : ℝ) :
    F.pair (ind (F.ge t)) = callPayoff F.law t + rk (F.ge t) * t := by
  have h := F.realizes.pair_ind (F.realizes.event_ge t)
  rw [F.realizes.cut_ge, law_grid] at h
  rw [h, ← F.law_real_Ici t]
  exact integral_Ici_id hF t

theorem hn_degree : F.degree.hn = F := by
  symm
  apply Degree.IsHN.eq
  intro t
  apply (F.degree.net_le_profit _ _).antisymm
  rw [Degree.coe_profit]
  refine iSup_le fun x => ?_
  simp only [Degree.net, degree_apply hF, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  rw [pair_ind_ge hF, mul_comm _ t, add_sub_cancel_right]
  exact pair_ind_sub_le_call hF x t

theorem degree_scale (a : NNReal) : (F.scale a).degree = a • F.degree := by
  ext x
  rw [degree_apply (hF.scale _), Degree.smul_apply, degree_apply hF,
    scale_pair _ _ a.coe_nonneg, EReal.coe_mul]

omit hF

@[simp] theorem degree_constant (a : ℝ) :
    (constant (L := L) a).degree = .flat a := by
  ext x
  rw [degree_apply (bounded_constant _).l2.l1, constant_pair, mean_ind]
  rfl

@[simp] theorem degree_zero : (0 : Score L).degree = 0 := by
  ext; simp [zero_def]

@[simp] theorem degree_ind (x : L) : (ind x).degree = .cut x := by
  ext y
  rw [degree_apply (bounded_ind _).l2.l1, ind_pair_ind, inf_comm]
  rfl

end OAI.NumberTheory.Langlands.Score

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

@[simp] theorem hn_cut (x : L) : (cut x).hn = .ind x := by
  rw [← Score.degree_ind, Score.hn_degree (Score.bounded_ind _).l2.l1]

end OAI.NumberTheory.Langlands.Degree
