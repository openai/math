module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatTimeBarrier

/-!
# Ring the clock
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

@[expose] def walkTimeBound (v a T : ℝ) := |driftSq a T| + |temporalBoundSq v a T|

lemma walkTimeBound_nn (v a T) : 0 ≤ walkTimeBound v a T := by unfold walkTimeBound; positivity

variable {k : Kind}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [Keel] [QuotientMetricLaws] [Comparison.{u}]
  {B : Form X} (hb : B.Valid)
  {m : Face k} {F : ℝ → k.Plane → X} (h : DigitBand m F)
  (hc : ∀ t ≥ 0, Continuous (F t))
  (hs : ∀ s, Stands m s F)
  {v a : ℝ} (hv : Stride v)
  {P : k.Plane → ℝ} (w : GrowthWeight a P) (hf : SupportedAction P 1 (F 0))
  {r T : ℝ} (hr : r ∈ Ioc 0 1) (hT : 0 ≤ T)

include hb h hc hs hv w hf hr hT

lemma DigitBand.gong (q) {δ} (hd : r ≤ δ) (n : ℕ) (hn : n * dial k r ≤ T) :
    ∀ t ∈ Icc 0 T, ∀ x,
      dist (walk r n (F 0) x) (F t x) ^ 2 ≤
        (walkTimeBound v a T * (P q ^ 2 * Real.exp a ^ 2)) *
          chime q a T δ (t - n*dial k r) t x := by
  have d0 := hr.1.trans_le hd
  have z : 0 ∈ Icc (0 : ℝ) T := ⟨le_rfl,hT⟩
  let K := walkTimeBound v a T * (P q ^ 2 * Real.exp a ^ 2)
  have k0 := walkTimeBound_nn v a T
  have nn : 0 ≤ K := by unfold K; positivity
  have fund {b c j t : ℝ} {x} (ht : t ∈ Icc 0 T)
      (hb : b ≤ walkTimeBound v a T) (c0 : 0 ≤ c) (hc : c ≤ |j| + δ) :
      b * P x ^ 2 * c ≤ K * chime q a T δ j t x := by
    unfold K
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul hb
      ((mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans (absorb_timeBarrier w ht d0 q j))
      (by positivity) k0
  induction n with
  | zero =>
    intro t ht x
    refine (h.time hv w hf hc ht z x).trans (fund ht ?_ (abs_nonneg _) ?_)
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    · simpa using d0.le
  | succ n ih =>
    intro t ht x
    have hn0 : 0 ≤ n * dial k r := mul_nonneg (Nat.cast_nonneg _) (dial_pos k hr.1).le
    rw [walk_succ, Nat.cast_succ]
    rw [Nat.cast_succ] at hn
    specialize ih (by linarith [dial_pos k hr.1])
    let c := (n+1) * dial k r
    have cs : dial k r ≤ c := by unfold c; linarith
    have lip := walk_lip hf.lip hr.1 n
    obtain ⟨g,hg⟩ := pool x hr.1 lip.continuous
    rw [← hg.hopeq hr.1 lip.continuous]
    rw [show t - (n+1)*dial k r = t - c + gauge x x by simp [c]]
    refine hg.cylinder m hb lip (hs _) (h.cont hv w hf hc)
      (fun u y => K * chime q a T δ (u - c + gauge x y) u y)
      ?_ ?_ ?_ ht (mem_closedBall_self hr.1.le)
    · intro u hu y hy
      exact ((grade_timeBarrier w.nn hu hr hd cs hy q).mul nn).mono (by simp)
    · intro u hu y hy
      rw [gauge_side hy,show u-c+dial k r = u-n*dial k r by unfold c; ring]
      exact ih u hu y
    · intro y hy
      exact (hg.motion hb w hf hr hn hy).trans
        (fund z ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
          ((dial_pos k hr.1).le.trans cs) (by
            change c ≤ _
            linarith [neg_le_abs (0 - c + gauge x y), gauge_r hr hy]))

@[expose] def bell (v a T : ℝ) :=
  walkTimeBound v a T * Real.exp a ^ 2 * barrierBound a T

omit hT

lemma DigitBand.error {t} (ht : t ∈ Icc 0 T) (n : ℕ) (hn : n*r^2 ≤ T) (x) :
    dist (walk r n (F 0) x) (F t x) ^ 2 ≤
      bell v a T * P x ^ 2 * (r + |t - n*r^2/4|) := by
  obtain ⟨δ,hd,b⟩ := barrierBound_timeBarrier w.nn ht hr hn x
  refine (h.gong hb hc hs hv w hf hr (ht.1.trans ht.2) x hd n
    ((mul_le_mul_of_nonneg_left (dial_le hr k) (Nat.cast_nonneg _)).trans hn)
    t ht x).trans ?_
  exact (mul_le_mul_of_nonneg_left b (mul_nonneg (walkTimeBound_nn v a T)
    (by positivity))).trans_eq (by unfold bell; ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
