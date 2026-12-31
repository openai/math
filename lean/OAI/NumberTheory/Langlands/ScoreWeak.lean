module

public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.MeasureTheory.Langlands.WeakScaled
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.MeasureTheory.Langlands.Weak.WeakRect
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Weak convergence of score laws

The level comparison gives convergence of upper quadrant masses on a dense set, which
together with total-mass convergence gives weak convergence of pair laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Topology
open Filter hiding map_top map_inf

namespace OAI.NumberTheory.Langlands

namespace Score

variable {L : Type*} [CompleteLattice L] [Ranked L] (F G : Score L)

/-- All but countably many thresholds are continuity levels. -/
lemma countable_gt_ne_ge : {t | F.gt t ≠ F.ge t}.Countable := by
  let s (t) := Ioo (rk (F.gt t)) (rk (F.ge t))
  have dis {t u} (h : t < u) : Disjoint (s t) (s u) :=
    Set.disjoint_left.mpr fun _ hx hy =>
      (hx.1.trans hy.2).not_ge (rk_mono (F.ge_le_gt h))
  apply Set.PairwiseDisjoint.countable_of_isOpen (s := s)
  · intro t _ u _ h
    exact h.lt_or_gt.elim (fun h => dis h) (fun h => (dis h).symm)
  · exact fun _ _ => isOpen_Ioo
  · exact fun t ht => nonempty_Ioo.mpr (rk_strictMono (lt_of_le_of_ne (F.gt_le_ge t) ht))

lemma dense_gt_eq_ge : Dense {t | F.gt t = F.ge t} := by
  simpa [Set.compl_ofPred] using F.countable_gt_ne_ge.dense_compl ℝ

def fLaw : FiniteMeasure ℝ := ⟨F.law, inferInstance⟩

def fPairLaw : FiniteMeasure (ℝ × ℝ) := ⟨F.pairLaw G, inferInstance⟩

@[simp] lemma toMeasure_fLaw : F.fLaw.toMeasure = F.law := rfl

@[simp] lemma toMeasure_fPairLaw : (F.fPairLaw G).toMeasure = F.pairLaw G := rfl

end Score

namespace RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score (L i)} {F G : Score M}

namespace HasScore

open MeasureTheory.Langlands

omit [∀ i, CutOK (L i)] [CutOK M] in
lemma at_level (hf : R.HasScore f F) {t : ℝ} (ht : F.gt t = F.ge t) :
    R (fun i => (f i).ge t) = F.ge t :=
  le_antisymm (hf.upper _) (ht.ge.trans (hf.lower _))

lemma tendsto_pairLaw (hf : R.HasScore f F) (hg : R.HasScore g G) :
    Tendsto (fun i => (c i).toNNReal • (f i).fPairLaw (g i)) U.f (𝓝 (F.fPairLaw G)) := by
  refine Weak.tendsto_of_upper F.dense_gt_eq_ge G.dense_gt_eq_ge ?_ ?_
  · rw [Score.toMeasure_fPairLaw, Score.pairLaw_real_univ]
    have h := R.tendsto_rk ⊤
    rw [map_top] at h
    refine h.congr' ?_
    filter_upwards [R.nonneg] with i hi
    rw [FiniteMeasure.toMeasure_smul, Score.toMeasure_fPairLaw, measureReal_nnreal_smul_apply,
      Score.pairLaw_real_univ, Real.coe_toNNReal _ hi]
    rfl
  · intro x hx y hy
    rw [Score.toMeasure_fPairLaw, Score.pairLaw_real_Ici_prod_Ici]
    have h := R.tendsto_rk ((fun i => (f i).ge x) ⊓ (fun i => (g i).ge y))
    rw [map_inf R, hf.at_level hx, hg.at_level hy] at h
    refine h.congr' ?_
    filter_upwards [R.nonneg] with i hi
    rw [FiniteMeasure.toMeasure_smul, Score.toMeasure_fPairLaw, measureReal_nnreal_smul_apply,
      Score.pairLaw_real_Ici_prod_Ici, Real.coe_toNNReal _ hi]
    rfl

lemma weak_pairLaw (hf : R.HasScore f F) (hg : R.HasScore g G) :
    WeakScaled U.f c (fun i => (f i).pairLaw (g i)) (F.pairLaw G) :=
  ⟨R.nonneg, hf.tendsto_pairLaw hg⟩

lemma weak_law (hf : R.HasScore f F) :
    WeakScaled U.f c (fun i => (f i).law) F.law := by
  apply (hf.weak_pairLaw hf).mapped continuous_fst
  · intro i
    simpa only [Score.law_pairGrid] using ((f i).realizes_fst (f i)).law
  · simpa only [Score.law_pairGrid] using (F.realizes_fst F).law

lemma tendsto_law (hf : R.HasScore f F) :
    Tendsto (fun i => (c i).toNNReal • (f i).fLaw) U.f (𝓝 F.fLaw) :=
  hf.weak_law.tendsto

end HasScore
end RankLimit
end OAI.NumberTheory.Langlands
