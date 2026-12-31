module

public import OAI.NumberTheory.Langlands.RankLip
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith

/-!
# Rank-Lipschitz action on scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter Topology

/-- Domination test: the difference of closed tails is given by a
continuous monotone functional of a flag. -/
theorem Score.le_measure_of_tail {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [MetricSpace L] [RankMetric L] (F : Score L)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : L → ℝ) (um : Monotone u) (uc : Continuous u) (u0 : u ⊥ = 0)
    (tail : ∀ t, ν.real (Ici t) - μ.real (Ici t) = u (F.ge t)) :
    μ ≤ ν := by
  let f : StieltjesFunction ℝ := {
    toFun t := -u (F.gt t)
    mono' := fun _ _ h => neg_le_neg (um (F.gt_antitone h))
    right_continuous' t := continuousWithinAt_Ioi_iff_Ici.mp
      (((uc.tendsto _).comp (F.tendsto_gt_right t)).neg) }
  have hl : Tendsto f atBot (𝓝 (-u ⊤)) :=
    ((uc.tendsto _).comp F.tendsto_gt_atBot).neg
  have hu : Tendsto f atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -u ⊥ by rw [u0, neg_zero]]
    exact ((uc.tendsto _).comp F.tendsto_gt_atTop).neg
  have : IsFiniteMeasure f.measure := f.isFiniteMeasure hl hu
  have e : ν = μ + f.measure := by
    apply Measure.ext_of_Ici
    intro t
    have hm : Function.leftLim f t = -u (F.ge t) :=
      leftLim_eq_of_tendsto (((uc.tendsto _).comp (F.tendsto_gt_left t)).neg)
    rw [Measure.add_apply, f.measure_Ici hu, hm, zero_sub, neg_neg,
      ← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_add measureReal_nonneg (u0.ge.trans (um bot_le)), ← tail,
      add_sub_cancel]
  rw [e]
  intro s
  rw [Measure.add_apply]
  exact le_self_add

namespace RankLip

section

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M]
  (f : RankLip L M)

theorem lipschitz {c : NNReal} (h : RankBound f c) : LipschitzWith c f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_rdist, dist_eq_rdist]
  exact f.rdist_le h x y

theorem continuous : Continuous f := by
  obtain ⟨c, hc, h⟩ := f.bound
  exact (f.lipschitz (c := ⟨c, hc⟩) h).continuous

end

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] (f : RankLip L M)

/-- Apply levelwise on flags. -/
def mapScore (F : Score L) : Score M :=
  letI := Ranked.metricSpace L
  letI := Ranked.metricSpace M
  F.push f f.monotone f.continuous f.map_bot f.map_top

@[simp] theorem ge_mapScore (F : Score L) (t : ℝ) :
    (f.mapScore F).ge t = f (F.ge t) := rfl

@[simp] theorem gt_mapScore (F : Score L) (t : ℝ) :
    (f.mapScore F).gt t = f (F.gt t) := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  exact F.gt_push t

theorem law_mapScore_le {c : NNReal} (h : RankBound f c) (F : Score L) :
    (f.mapScore F).law ≤ c • F.law := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  apply F.le_measure_of_tail (fun x => (c : ℝ) * rk x - rk (f x))
  · intro x y hxy
    dsimp only
    have := h hxy
    rw [mul_sub] at this
    linarith
  · exact (continuous_const.mul continuous_rk).sub (continuous_rk.comp f.continuous)
  · simp
  · intro t
    rw [measureReal_nnreal_smul_apply, Score.law_real_Ici, Score.law_real_Ici, ge_mapScore]

theorem l2_mapScore (F : Score L) (h : F.L2) : (f.mapScore F).L2 := by
  obtain ⟨c, hc, hc'⟩ := f.bound
  exact (Integrable.smul_measure_nnreal h).mono_measure (f.law_mapScore_le (c := ⟨c, hc⟩) hc' F)

def mapScore2 (F : Score2 L) : Score2 M := ⟨_, f.l2_mapScore _ F.l2⟩

@[simp] theorem toScore_mapScore2 (F : Score2 L) :
    (f.mapScore2 F).toScore = f.mapScore F := rfl

end RankLip

end OAI.NumberTheory.Langlands
