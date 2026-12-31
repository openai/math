module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Extending a score with a maximum on the kernel

Pull back all level sets, up to a prescribed cap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mor

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {x y : C}
  (p : Mor x y) (T : ℝ) (f : Score (Sb y))

open scoped RankMetric

def canopy : Score (Sb x) where
  ge t := p.pull (f.ge t) ⊓ (Score.constant T).ge t
  ge_eq t := by
    rw [f.ge_eq t, (Score.constant T).ge_eq t]
    simp only [p.gc.u_iInf, iInf_inf_eq]
  iSup_ge_eq_top := by
    have h := (p.continuous_pull.tendsto _).comp f.tendsto_ge_atBot
    rw [pull_top] at h
    refine top_unique (le_of_tendsto h ?_)
    filter_upwards [Filter.eventually_le_atBot T] with t ht
    simpa [Score.ge_constant, ht] using
      le_iSup (fun t => p.pull (f.ge t) ⊓ (Score.constant T).ge t) t
  iInf_ge_eq_bot := by
    rw [iInf_inf_eq, Score.iInf_ge_eq_bot, inf_bot_eq]

lemma ge_canopy (t : ℝ) :
    (p.canopy T f).ge t = p.pull (f.ge t) ⊓ (Score.constant T).ge t := rfl

lemma gt_canopy (t : ℝ) :
    (p.canopy T f).gt t = p.pull (f.gt t) ⊓ (Score.constant T).gt t :=
  tendsto_nhds_unique ((p.canopy T f).tendsto_ge_right t)
    (((p.continuous_pull.tendsto _).comp (f.tendsto_ge_right t)).inf_nhds
      ((Score.constant T).tendsto_ge_right t))

variable {T}

lemma ge_canopy_of_le {t : ℝ} (h : t ≤ T) : (p.canopy T f).ge t = p.pull (f.ge t) := by
  simp [ge_canopy, Score.ge_constant, h]

lemma gt_canopy_of_lt {t : ℝ} (h : t < T) : (p.canopy T f).gt t = p.pull (f.gt t) := by
  simp [gt_canopy, Score.gt_constant, h]

lemma canopy_le : p.canopy T f ≤ .constant T := fun _ => inf_le_right

lemma ker_le_ge_canopy : p.ker ≤ (p.canopy T f).ge T := by
  rw [ge_canopy_of_le _ _ le_rfl]
  exact p.ker_le_pull _

variable {f}

lemma canopy_range {a : ℝ} (ha : Score.constant a ≤ f) (h : a ≤ T) :
    (p.canopy T f).InRange a T := by
  refine ⟨fun t => le_inf ?_ (Score.constant_mono h t), p.canopy_le _⟩
  refine le_trans ?_ (p.pull_mono (ha t))
  rw [Score.ge_constant, Score.ge_constant]
  split <;> simp

lemma addConst_canopy (c : ℝ) :
    (p.canopy T f).addConst c = p.canopy (T+c) (f.addConst c) := by
  ext t
  simp only [ge_canopy, Score.ge_addConst, Score.ge_constant, sub_le_iff_le_add]

lemma canopy_inf_constant {T' : ℝ} (h : T ≤ T') :
    p.canopy T' f ⊓ .constant T = p.canopy T (f ⊓ .constant T) := by
  ext t
  rw [Score.ge_inf, ge_canopy, ge_canopy, Score.ge_inf]
  simp only [Score.ge_constant]
  split_ifs <;> simp
  linarith

lemma le_canopy {g : Score (Sb x)} (hc : g ≤ .constant T)
    (hg : ∀ t, p.push (g.ge t) ≤ f.ge t) : g ≤ p.canopy T f :=
  fun t => le_inf (push_le_iff.mp (hg _)) (hc t)

open MeasureTheory

lemma cutLaw_canopy (hf : f ≤ .constant T) (x) :
    (p.canopy T f).cutLaw x =
      f.cutLaw (p.push x) + (rk (x ⊓ p.ker)).toNNReal • Measure.dirac T := by
  apply Score.cutLaw_eq
  intro t
  rw [measureReal_add_apply, Score.cutLaw_real_Ici, measureReal_nnreal_smul_apply,
    Real.coe_toNNReal _ (rk_nonneg _)]
  by_cases h : t ≤ T
  · rw [p.ge_canopy_of_le f h, inf_comm (f.ge _), ← p.push_inf_pull]
    have e : (Measure.dirac T).real (Set.Ici t) = 1 := by simp [Measure.real, h]
    rw [e, mul_one, inf_comm (p.pull _)]
    have he := (len C).sb_push_add p (x ⊓ p.pull (f.ge t))
    rw [inf_assoc, inf_eq_right.mpr (p.ker_le_pull _)] at he
    exact he
  · have e : f.ge t = ⊥ := le_bot_iff.mp (by simpa [Score.ge_constant, h] using hf t)
    simp [ge_canopy, Score.ge_constant, e, h, Measure.real]

lemma pair_ind_canopy (hf : f ≤ .constant T) (hl : f.L1) (x) :
    (p.canopy T f).pair (.ind x) =
      f.pair (.ind (p.push x)) + T * rk (x ⊓ p.ker) := by
  rw [Score.pair_ind, Score.pair_ind, cutLaw_canopy p hf,
    integral_add_measure (hl.integrable_cutLaw _)
      ((integrable_dirac (by simp)).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (rk_nonneg _), mul_comm]

lemma Epic.mean_canopy {p : Mor x y} (hp : p.Epic) (hf : f ≤ .constant T)
    (hl : f.L1) :
    (p.canopy T f).mean = f.mean + T * rk p.ker := by
  rw [← Score.pair_ind_top, pair_ind_canopy p hf hl, push_top, hp.range,
    Score.pair_ind_top, top_inf_eq]

lemma Epic.canopy_push_ge {p : Mor x y} (hp : p.Epic) (hf : f ≤ .constant T) (t : ℝ) :
    p.push ((p.canopy T f).ge t) = f.ge t := by
  by_cases h : t ≤ T
  · rw [p.ge_canopy_of_le _ h, hp.push_pull]
  · have e : f.ge t = ⊥ := le_bot_iff.mp (by simpa [Score.ge_constant, h] using hf t)
    simp [ge_canopy, Score.ge_constant, h, e]

end OAI.NumberTheory.Langlands.Mor
