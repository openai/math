module

public import OAI.NumberTheory.Langlands.GradeSys.Rect
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# The vertical score

An increasing prefix family `UnitDepth` gives a centered uniform score.
Flat cuts (uniform depth) are orthogonal to it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace OAI.NumberTheory.Langlands

/-- Increasing prefixes of linear rank, using units in which total width is one. -/
structure UnitDepth (L : Type*) [CompleteLattice L] [Ranked L] where
  pref : ℝ → L
  monotone : Monotone pref
  zero : pref 0 = ⊥
  one : pref 1 = ⊤
  len {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) :
    rk (pref q) = q * rk (⊤ : L)

namespace UnitDepth

variable {L : Type*} [CompleteLattice L] [Ranked L] (D : UnitDepth L)

/-- Uniform fraction within a cut. -/
def Flat (x : L) : Prop :=
  ∀ q, 0 ≤ q → q ≤ 1 → rk (x ⊓ D.pref q) = q * rk x

theorem flat_top : D.Flat ⊤ := fun _ h h' => by rw [top_inf_eq, D.len h h']

theorem pref_bot {q : ℝ} (h : q ≤ 0) : D.pref q = ⊥ :=
  bot_unique ((D.monotone h).trans D.zero.le)

theorem pref_top {q : ℝ} (h : 1 ≤ q) : D.pref q = ⊤ :=
  top_unique (D.one.ge.trans (D.monotone h))

variable [CutOK L]

theorem len_flat {x : L} (hx : D.Flat x) (q : ℝ) :
    rk (x ⊓ D.pref q) = max (min q 1) 0 * rk x := by
  rcases le_total q 0 with h|h
  · rw [D.pref_bot h, inf_bot_eq, rk_bot, max_eq_right ((min_le_left ..).trans h), zero_mul]
  rw [max_eq_left (le_min h zero_le_one)]
  rcases le_total q 1 with h'|h'
  · rw [min_eq_left h', hx q h h']
  · rw [min_eq_right h', one_mul, D.pref_top h', inf_top_eq]

theorem continuous [MetricSpace L] [RankMetric L] : Continuous D.pref := by
  have he (q : ℝ) : rk (D.pref q) = max (min q 1) 0 * rk (⊤ : L) := by
    simpa only [top_inf_eq] using D.len_flat D.flat_top q
  have hc : Continuous (fun q => rk (D.pref q)) := by
    simp_rw [he]
    fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto p)).congr (fun q => ?_)
  rw [Real.dist_eq, dist_eq_rdist, rdist_eq]
  rcases le_total p q with h|h
  · rw [sup_eq_left.mpr (D.monotone h), inf_eq_right.mpr (D.monotone h)]
    exact abs_of_nonneg (sub_nonneg.mpr (rk_mono (D.monotone h)))
  · rw [sup_eq_right.mpr (D.monotone h), inf_eq_left.mpr (D.monotone h), abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr (rk_mono (D.monotone h)))

/-- Vertical score with centered unit width. -/
def score : Score L :=
  letI := Ranked.metricSpace L
  Score.ofLimits (fun t => D.pref (1/2 - t))
    (fun _ _ h => D.monotone (sub_le_sub_left h _))
    (fun t => ((D.continuous.comp (continuous_const.sub continuous_id')).tendsto t).mono_left
      nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-1/2)).mono (fun _ h =>
      (D.pref_top (by linarith)).symm)))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (1/2)).mono (fun _ h =>
      (D.pref_bot (by linarith)).symm)))

theorem ge_score (t : ℝ) : D.score.ge t = D.pref (1/2 - t) := rfl

theorem gt_score (t : ℝ) : D.score.gt t = D.pref (1/2 - t) := by
  let := Ranked.metricSpace L
  exact tendsto_nhds_unique (D.score.tendsto_ge_right t)
    (((D.continuous.comp (continuous_const.sub continuous_id')).tendsto t).mono_left
      nhdsWithin_le_nhds)

theorem inRange : D.score.InRange (-1/2) (1/2) := by
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot, ge_score, gt_score]
  exact ⟨D.pref_top (by norm_num), D.pref_bot (by norm_num)⟩

theorem bounded : D.score.Bounded := ⟨_, _, D.inRange⟩

/-- As a point in score space. -/
def flag : Score2 L := ⟨D.score, D.bounded.l2⟩

private theorem cutLaw {x : L} (hx : D.Flat x) :
    D.score.cutLaw x =
      NNReal.mk (rk x) (rk_nonneg x) • volume.restrict (Icc (-1/2) (1/2)) := by
  apply D.score.cutLaw_eq
  intro t
  rw [measureReal_nnreal_smul_apply, ge_score, inf_comm, D.len_flat hx, measureReal_def,
    Measure.restrict_apply measurableSet_Ici,
    show Ici t ∩ Icc (-1/2) (1/2) = Icc (max t (-1/2)) (1/2) by ext; simp [and_assoc],
    ← measureReal_def,
    Real.volume_real_Icc]
  rw [show (1:ℝ)/2 - max t (-1/2) = min (1/2 - t) 1 by
    rcases le_total t (-1/2) with h|h
    · rw [max_eq_right h, min_eq_right (by linarith)]; norm_num
    · rw [max_eq_left h, min_eq_left (by linarith)]]
  exact mul_comm _ _

theorem law :
    D.flag.law =
      NNReal.mk (rk (⊤ : L)) (rk_nonneg _) • volume.restrict (Icc (-1/2) (1/2)) :=
  D.score.cutLaw_top.symm.trans (D.cutLaw D.flat_top)

theorem pair_ind {x : L} (hx : D.Flat x) :
    D.flag.pair (.ind x) = 0 := by
  change D.score.pair _ = _
  rw [Score.pair_ind, D.cutLaw hx, integral_smul_nnreal_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)/2 ≤ 1/2), integral_id]
  norm_num

theorem mean : D.flag.mean = 0 := by
  rw [← Score.pair_ind_top]
  exact D.pair_ind D.flat_top

theorem pair_self : D.flag.pair D.flag = rk (⊤ : L) / 12 := by
  rw [Score.pair_self_eq_integral, law, integral_smul_nnreal_measure,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)/2 ≤ 1/2), integral_pow]
  rw [NNReal.smul_def]
  change rk (⊤ : L) * _ = _
  norm_num
  ring

theorem pair_eq_zero (F : Score2 L) (h : ∀ t, D.Flat (F.ge t)) :
    D.flag.pair F = 0 := by
  rw [(D.flag.l2.pair_by_layer F.l2).2]
  have he (t : ℝ) : D.flag.pairLayer F t = 0 := by
    simp only [Score.pairLayer, D.pair_ind (h t), D.mean, ite_self, sub_self]
  simp only [he, integral_zero]

/-- Transport prefixes along grading. -/
def post {M : Type*} [CompleteLattice M] [Ranked M]
    (f : RankMono L M) : UnitDepth M where
  pref q := f (D.pref q)
  monotone := f.monotone.comp D.monotone
  zero := by rw [D.zero, f.map_bot]
  one := by rw [D.one, f.map_top]
  len h h' := by rw [f.rk_apply, D.len h h', mul_left_comm, ← f.rk_apply, f.map_top]

theorem map_flag {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    (f : RankMono L M) : f.mapScore2 D.flag = (D.post f).flag := rfl

end UnitDepth

namespace GradeSys

variable (S : GradeSys)

/-- Prefixes as a normalized family. -/
def unitDepth (w : PosReal) : UnitDepth (S.win w) where
  pref q := S.pref w (q * w.val)
  monotone _ _ h := S.pref_mono w (mul_le_mul_of_nonneg_right h w.property.le)
  zero := by rw [zero_mul, pref_zero]
  one := by rw [one_mul, pref_full]
  len {q} h h' := by
    apply mul_left_cancel₀ w.property.ne'
    rw [S.len_pref (mul_nonneg h w.property.le) (mul_le_of_le_one_left w.property.le h'),
      S.rk_top]
    ring

/-- Centered vertical with unit width. -/
def vertical (w : PosReal) : Score2 (S.win w) := (S.unitDepth w).flag

theorem ge_vertical (w : PosReal) (t : ℝ) :
    (S.vertical w).ge t = S.pref w ((1/2 - t) * w.val) := rfl

theorem Rect.flat {S : GradeSys} {c : ∀ w, S.win w} (h : S.Rect c) (w : PosReal) :
    (S.unitDepth w).Flat (c w) := by
  intro q hq hq'
  apply mul_left_cancel₀ w.property.ne'
  change S.cum (c w) (q * w.val) = _
  rw [h.cum_eq (mul_nonneg hq w.property.le) (mul_le_of_le_one_left w.property.le hq')]
  ring

theorem vertical_pair_rect (F : ∀ w, Score2 (S.win w))
    (h : ∀ t, S.Rect (fun w => (F w).ge t)) (w : PosReal) :
    (S.vertical w).pair (F w) = 0 :=
  (S.unitDepth w).pair_eq_zero _ (fun t => (h t).flat w)

end OAI.NumberTheory.Langlands.GradeSys
