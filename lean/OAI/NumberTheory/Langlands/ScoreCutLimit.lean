module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Constructing a limiting scored flag

A sequence (or filter) of scored flags Cauchy in a weak sense, allowing
small rank gap with slightly shifted test levels, converges on almost
all levels to a scored flag. We first find enough convergent levels:
all continuity points of the limsup of ranks. Then we interpolate,
checking proper tails by comparison to individual flags of the sequence.
-/

public section

open Filter MeasureTheory Topology Set

namespace OAI.NumberTheory.Langlands

open scoped RankMetric

theorem tendsto_gap {L : Type*} [Lattice L] [Ranked L] [MetricSpace L] [RankMetric L]
    {ι : Type*} {l : Filter ι} {f g : ι → L} {x y : L}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap x y)) :=
  (continuous_gap.tendsto _).comp (hf.prodMk_nhds hg)

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem countable_ge_ne_gt (F : Score L) : {t | F.ge t ≠ F.gt t}.Countable := by
  have hm : Antitone (fun t => rk (F.ge t)) := fun _ _ h => rk_mono (F.ge_antitone h)
  let := Ranked.metricSpace L
  apply hm.countable_not_continuousAt.mono
  intro t h hc
  apply h
  refine (eq_of_le_of_rk_ge (F.gt_le_ge _) ?_).symm
  exact le_of_eq (tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
    ((continuous_rk.tendsto _).comp (F.tendsto_ge_right t)))

theorem ae_ge_eq_gt (F : Score L) : ∀ᵐ t, F.ge t = F.gt t :=
  ae_iff.mpr (F.countable_ge_ne_gt.measure_zero _)

variable [MetricSpace L] [RankMetric L] {ι : Type*} {l : Filter ι} [NeBot l]
    {f : ι → Score L}
    (hc : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ S ∈ l,
      ∀ i ∈ S, ∀ j ∈ S, ∀ s t : ℝ, s + a ≤ t →
        gap ((f i).ge t) ((f j).ge s) ≤ ε)

include hc

private theorem ae_exists_tendsto :
    ∀ᵐ t : ℝ, ∃ x, Tendsto (fun i => (f i).ge t) l (𝓝 x) := by
  let r (s : ℝ) (i : ι) := rk ((f i).ge s)
  let m s := limsup (r s) l
  have ub (s) : l.IsBoundedUnder (· ≤ ·) (r s) :=
    isBoundedUnder_of_eventually_le (.of_forall fun _ => rk_mono le_top)
  have lb (s) : l.IsCoboundedUnder (· ≤ ·) (r s) :=
    isCoboundedUnder_le_of_le l fun _ => rk_mono bot_le
  have hm : Antitone m := fun _ _ h => limsup_le_limsup
    (.of_forall fun i => rk_mono ((f i).ge_antitone h)) (lb _) (ub _)
  have : ∀ᵐ t, ContinuousAt m t := ae_iff.mpr
    (hm.countable_not_continuousAt.measure_zero _)
  filter_upwards [this] with t ht
  suffices h : Cauchy (l.map fun i => (f i).ge t) from cauchy_iff_exists_le_nhds.mp h
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨y, hy, hy'⟩ : ∃ y, t < y ∧ m t - ε/8 < m y :=
    ((show ∀ᶠ y in 𝓝[>] t, t < y from self_mem_nhdsWithin).and
      ((ht.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (show m t - ε/8 < m t by linarith)))).exists
  obtain ⟨S,hS,h⟩ := hc (y-t) (by linarith) (ε/8) (by linarith)
  obtain ⟨i,hi,iS⟩ :=
    ((frequently_lt_of_lt_limsup (lb y) hy').and_eventually hS).exists
  refine ⟨Metric.ball ((f i).ge y) (ε/2), ?_, ?_⟩
  · change ∀ᶠ j in l, dist ((f j).ge t) ((f i).ge y) < ε/2
    filter_upwards [hS, eventually_lt_of_limsup_lt
      (show m t < m t + ε/8 by linarith) (ub t)] with j jS hj
    have h' := h i iS j jS t y (by linarith)
    dsimp [r] at hi hj
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm]
    unfold gap at h'
    linarith
  · intro x hx z hz
    rw [Metric.mem_ball] at hx hz
    linarith [dist_triangle_right x z ((f i).ge y)]

theorem exists_limit_of_cauchy_gap :
    ∃ F : Score L, ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t)) := by
  let D := {t | ∃ x, Tendsto (fun i => (f i).ge t) l (𝓝 x)}
  have hD := ae_exists_tendsto hc
  have dense : Dense D := Measure.dense_of_ae hD
  choose X hX using fun d : D => d.property
  have hm : Antitone X := fun _ _ h => le_of_tendsto_of_tendsto' (hX _) (hX _)
    fun i => (f i).ge_antitone h
  let Y (t : ℝ) := ⨅ d : D, ⨅ (_ : d.1 < t), X d
  have upper (t : ℝ) (d : D) (h : d.1 < t) : Y t ≤ X d := iInf₂_le d h
  have lower (d : D) : X d ≤ Y d.1 := le_iInf₂ fun _ h => hm h.le
  have reg (t : ℝ) : Y t = ⨅ s, ⨅ (_ : s < t), Y s := by
    refine le_antisymm (le_iInf₂ fun s hs => le_iInf₂ fun d hd =>
      upper _ d (hd.trans hs)) (le_iInf₂ fun d hd => ?_)
    obtain ⟨s,hds,hst⟩ := exists_between hd
    exact iInf₂_le_of_le s hst (upper _ d hds)
  have topY : ⨆ t, Y t = ⊤ := by
    apply top_unique
    rw [← gap_nonpos]
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨S,hS,h⟩ := hc 1 zero_lt_one ε hε
    obtain ⟨i,iS⟩ := Filter.nonempty_of_mem hS
    refine le_of_tendsto' (tendsto_gap (f i).tendsto_ge_atBot tendsto_const_nhds) fun t => ?_
    obtain ⟨x,xD,hx⟩ := dense.exists_lt (t-1)
    let d : D := ⟨x,xD⟩
    have hxt : d.1 + 1 ≤ t := (lt_sub_iff_add_lt.mp hx).le
    refine (gap_anti_right (le_iSup_of_le _ (lower d)) _).trans ?_
    exact le_of_tendsto (tendsto_gap tendsto_const_nhds (hX d))
      (mem_of_superset hS (fun j jS => h i iS j jS _ _ hxt))
  have botY : ⨅ t, Y t = ⊥ := by
    apply bot_unique
    rw [← gap_nonpos]
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    obtain ⟨S,hS,h⟩ := hc 1 zero_lt_one ε hε
    obtain ⟨i,iS⟩ := Filter.nonempty_of_mem hS
    refine le_of_tendsto' (tendsto_gap tendsto_const_nhds (f i).tendsto_ge_atTop) fun t => ?_
    obtain ⟨x,xD,hx⟩ := dense.exists_gt (t+1)
    let d : D := ⟨x,xD⟩
    have hxt : t + 1 ≤ d.1 := le_of_lt hx
    obtain ⟨s,hs⟩ := exists_gt d.1
    refine (gap_mono_left (iInf_le_of_le s (upper _ d hs)) _).trans ?_
    exact le_of_tendsto (tendsto_gap (hX d) tendsto_const_nhds)
      (mem_of_superset hS (fun j jS => h j jS i iS _ _ hxt))
  let F : Score L := ⟨Y,reg,topY,botY⟩
  refine ⟨F,?_⟩
  filter_upwards [hD, F.ae_ge_eq_gt] with t tD ht
  let d : D := ⟨t,tD⟩
  have e : F.ge t = X d := le_antisymm
    (le_trans (le_of_eq ht) (iSup₂_le fun _ h => upper _ d h)) (lower d)
  rw [e]
  exact hX d

end OAI.NumberTheory.Langlands.Score
