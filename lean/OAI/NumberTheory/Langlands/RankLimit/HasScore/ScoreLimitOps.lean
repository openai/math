module

public import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.NumberTheory.Langlands.RankedScoreGrid
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Operations on score limits

For binary maps: one inequality is immediate by the level formula, and the law of the result
is known by weak convergence; compare ranks to get equality (first at continuity levels).
-/

public section

open Filter hiding map_inf
open MeasureTheory Set Topology

namespace OAI.NumberTheory.Langlands.RankLimit.HasScore

open MeasureTheory.Langlands

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score (L i)} {F G : Score M}

/-- Lower level inequality plus weak convergence suffice to identify a limit. -/
lemma of_lower_weak
    (hl : ∀ t, F.gt t ≤ R (fun i => (f i).ge t))
    (hw : WeakScaled U.f c (fun i => (f i).law) F.law) : R.HasScore f F := by
  have upper (t) : rk (R (fun i => (f i).ge t)) ≤ rk (F.ge t) := by
    let μ (i) := (c i).toNNReal • bundledFinite (f i).law
    have lim := R.tendsto_rk (fun i => (f i).ge t)
    have h : Tendsto (fun i => (μ i).toMeasure.real (Ici t)) U.f
        (𝓝 (rk (R (fun i => (f i).ge t)))) := by
      apply lim.congr'
      filter_upwards [R.nonneg] with i hi
      change _ = ((c i).toNNReal • (f i).law).real _
      rw [measureReal_nnreal_smul_apply, Score.law_real_Ici, Real.coe_toNNReal _ hi]
    have h' : Tendsto (fun i => (μ i).toMeasure (Ici t)) U.f
        (𝓝 (ENNReal.ofReal (rk (R (fun i => (f i).ge t))))) := by
      refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr fun i => ?_
      dsimp only [Function.comp_apply]
      rw [ofReal_measureReal]
    have hle : U.f.limsup (fun i => (μ i).toMeasure (Ici t)) ≤ F.law (Ici t) :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hw.tendsto isClosed_Ici
    rw [h'.limsup_eq, ← ofReal_measureReal, Score.law_real_Ici] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (rk_nonneg _)).mp hle
  refine ⟨hl, fun t => ?_⟩
  rw [F.ge_eq t]
  refine le_iInf₂ fun s hs => ?_
  obtain ⟨u, hu, hsu, hut⟩ := F.dense_gt_eq_ge.exists_between hs
  change F.gt u = F.ge u at hu
  have e : R (fun i => (f i).ge u) = F.ge u := by
    rcases (hu.ge.trans (hl u)).eq_or_lt with h | h
    · exact h.symm
    · exact ((rk_strictMono h).not_ge (upper u)).elim
  exact (R.mono (.of_forall fun i => (f i).ge_antitone hut.le)).trans
    (e.le.trans (F.ge_antitone hsu.le))

private lemma exists_left {x : ℝ} {s : Set ℝ} (h : s ∈ 𝓝 x) : ∃ y < x, y ∈ s :=
  (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds h) :
    ∀ᶠ y in 𝓝[<] x, y ∈ Iio x ∧ y ∈ s).exists

lemma map2 (hf : R.HasScore f F) (hg : R.HasScore g G)
    (φ : ℝ × ℝ → ℝ) (hm : Monotone φ) (hc : Continuous φ) :
    R.HasScore (fun i => (f i).map2 (g i) φ hm) (F.map2 G φ hm) := by
  apply of_lower_weak
  · intro t
    rw [Score.gt_map2]
    refine iSup₂_le fun p hp => ?_
    obtain ⟨a,ha,b,hb,h⟩ := mem_nhds_prod_iff.mp
      ((hc.tendsto p) (lt_mem_nhds hp))
    obtain ⟨x,hxp,hx⟩ := exists_left ha
    obtain ⟨y,hyp,hy⟩ := exists_left hb
    have ht : t < φ (x,y) := h (show (x,y) ∈ a ×ˢ b from ⟨hx,hy⟩)
    refine (inf_le_inf ((F.ge_le_gt hxp).trans (hf.lower x))
      ((G.ge_le_gt hyp).trans (hg.lower y))).trans ?_
    rw [← map_inf R]
    refine R.mono (.of_forall fun i => le_trans ?_ ((Score.map2 ..).gt_le_ge t))
    rw [Score.gt_map2]
    exact le_iSup₂_of_le (x,y) ht le_rfl
  · apply (hf.weak_pairLaw hg).mapped hc
    · intro i
      simpa only [Score.law_pairGrid] using
        (((f i).realizes_fst (g i)).map2 ((f i).realizes_snd (g i)) φ hm hc).law
    · simpa only [Score.law_pairGrid] using
        ((F.realizes_fst G).map2 (F.realizes_snd G) φ hm hc).law

lemma add (hf : R.HasScore f F) (hg : R.HasScore g G) :
    R.HasScore (fun i => f i + g i) (F + G) :=
  hf.map2 hg _ _ (continuous_fst.add continuous_snd)

omit [∀ i, CutOK (L i)] [CutOK M]

private lemma map_ge_le {N : Type*} [CompleteLattice N] (H : Score N)
    {φ : ℝ → ℝ} (hm : Monotone φ) {s t} (h : φ s < t) :
    (H.map φ hm).ge t ≤ H.ge s := by
  refine ((H.map φ hm).ge_le_gt h).trans ?_
  rw [Score.gt_map]
  exact iSup₂_le fun _ hu => H.ge_antitone (hm.reflect_lt hu).le

lemma map (hf : R.HasScore f F) {ψ : I → ℝ → ℝ} {φ : ℝ → ℝ}
    (mi : ∀ i, Monotone (ψ i)) (m : Monotone φ)
    (hc : Continuous φ) (h : ∀ s, Tendsto (fun i => ψ i s) U.f (𝓝 (φ s))) :
    R.HasScore (fun i => (f i).map (ψ i) (mi i)) (F.map φ m) := by
  constructor
  · intro t
    rw [Score.gt_map]
    refine iSup₂_le fun s hs => ?_
    obtain ⟨x,hxs,hx⟩ := exists_left (hc.tendsto s (lt_mem_nhds hs))
    change t < φ x at hx
    refine ((F.ge_le_gt hxs).trans (hf.lower x)).trans (R.mono ?_)
    filter_upwards [(h x).eventually (lt_mem_nhds hx)] with i hi
    refine le_trans ?_ ((Score.map ..).gt_le_ge t)
    rw [Score.gt_map]
    exact le_iSup₂_of_le x hi le_rfl
  · intro t
    let X := R (fun i => ((f i).map (ψ i) (mi i)).ge t)
    change X ≤ _
    rw [Score.ge_eq_iInf_gt]
    refine le_iInf₂ fun s hs => ?_
    have left (x) (hx : φ x < t) : X ≤ F.ge x := by
      refine le_trans (R.mono ?_) (hf.upper x)
      filter_upwards [(h x).eventually (gt_mem_nhds hx)] with i hi
      exact map_ge_le _ _ hi
    have right (x) (hx : s < φ x) : F.ge x ≤ (F.map φ m).gt s := by
      rw [Score.gt_map]
      exact le_iSup₂_of_le x hx le_rfl
    obtain ⟨v,hsv,hvt⟩ := exists_between hs
    by_cases hl : ∀ x, φ x < v
    · refine le_trans ?_ bot_le
      rw [← F.iInf_ge_eq_bot]
      exact le_iInf fun x => left x ((hl x).trans hvt)
    by_cases hr : ∀ x, v ≤ φ x
    · refine le_trans le_top ?_
      rw [← F.iSup_ge_eq_top]
      exact iSup_le fun x => right x (hsv.trans_le (hr x))
    push Not at hl hr
    obtain ⟨b,hb⟩ := hl
    obtain ⟨a,ha⟩ := hr
    have hab : a < b := lt_of_not_ge (fun h => (ha.trans_le hb).not_ge (m h))
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le, hb⟩
    exact (left x (hx.trans_lt hvt)).trans (right x (hsv.trans_eq hx.symm))

lemma scale (hf : R.HasScore f F) {t : I → ℝ} {a : ℝ} (ht : Tendsto t U.f (𝓝 a)) :
    R.HasScore (fun i => (f i).scale (t i)) (F.scale a) :=
  hf.map _ _ (continuous_const.mul continuous_id)
    fun _ => (ht.max tendsto_const_nhds).mul tendsto_const_nhds

lemma addConst (hf : R.HasScore f F) {t : I → ℝ} {a : ℝ} (ht : Tendsto t U.f (𝓝 a)) :
    R.HasScore (fun i => (f i).addConst (t i)) (F.addConst a) :=
  hf.map _ _ (continuous_id.add continuous_const) fun _ => tendsto_const_nhds.add ht

end OAI.NumberTheory.Langlands.RankLimit.HasScore
