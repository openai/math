module

public import OAI.NumberTheory.Langlands.NormalLimit
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.RankedMoments

/-! Rank balance and uniform anti-concentration away from zero. -/

public section

namespace OAI.NumberTheory.Langlands.Score2.NormalLaw

open ProbabilityTheory _root_.MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {x : Score2 L}

lemma top (h : x.NormalLaw) : rk (⊤ : L) = 1 := by
  rw [← x.law_real_univ, h]
  simp

lemma balance (h : x.NormalLaw) {s : ℝ} (hs : s ≠ 0) :
    rk (x.ge s) + rk (x.ge (-s)) = 1 := by
  have symm : (x.law.map (fun y => -y)) = x.law := by
    rw [h, gaussianReal_map_neg, neg_zero]
  have pre : (fun y => -y) ⁻¹' Set.Ioi (-s) = (Set.Ici s)ᶜ := by ext; simp
  rw [h.ge_eq_gt (neg_ne_zero.mpr hs), ← x.law_real_Ioi, ← symm,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi, pre,
    measureReal_compl measurableSet_Ici, Score.law_real_Ici, Score.law_real_univ, h.top]
  ring

private lemma tail (h : x.NormalLaw) {s : ℝ} (hs : 0 < s) :
    rk (x.ge s) * s ≤ 2 * dist x 0 := by
  have g := x.gap_ge_mul_le 0 (by linarith : s/2 ≤ s)
  have e : (0 : Score2 L).ge (s/2) = ⊥ := by
    change (if s/2 ≤ 0 then ⊤ else ⊥ : L) = ⊥
    exact ite_eq_right (by linarith)
  rw [e, gap, inf_bot_eq, rk_bot, h.top, Real.sqrt_one] at g
  linarith

/-- If the interval is short and stays away from zero. -/
lemma buffer (h : x.NormalLaw) {r ε s t : ℝ} (hr : 0 < r) (he : 0 < ε)
    (hout : r ≤ s ∨ r ≤ -t) (hst : s ≤ t)
    (hsmall : t-s ≤ ε * (ε*r/2)) :
    rdist (x.ge t) (x.ge s) ≤ ε := by
  rcases le_total (ε*r/2) (dist x 0) with large|small
  · have p : 0 < dist x 0 := lt_of_lt_of_le (by positivity) large
    have hg : IsGaussian x.law := by rw [h]; infer_instance
    have hm : x.mean = 0 := by rw [Score.mean, h]; simp
    rw [rdist_comm]
    exact (rdist_ge_anti_concentration hg hm p hst).trans
      ((div_le_iff₀ p).mpr (hsmall.trans (by gcongr)))
  have e {a : ℝ} (ha : r ≤ a) : rk (x.ge a) ≤ ε := by
    have pa := hr.trans_le ha
    apply le_of_mul_le_mul_right _ pa
    refine (tail h pa).trans (le_trans (by linarith : _ ≤ ε * r) (by gcongr))
  rw [rdist_of_le (x.ge_antitone hst)]
  rcases hout with hs|ht
  · exact (sub_le_self _ (rk_nonneg _)).trans (e hs)
  · have us : rk (x.ge s) ≤ 1 := h.top ▸ rk_mono le_top
    linarith [h.balance (by linarith : t ≠ 0), e ht]

/-- Uniform buffer for positive or negative threshold. -/
lemma cushion (h : x.NormalLaw) {u ε a : ℝ} (hu : u ≠ 0) (he : 0 < ε)
    (h₁ : a ≤ |u|/2) (h₂ : 2*a ≤ ε * (ε * (|u|/2) / 2))
    {s t : ℝ} (hs : u-a ≤ s) (ht : t ≤ u+a) (hst : s ≤ t) :
    rdist (x.ge s) (x.ge t) ≤ ε := by
  rw [rdist_comm]
  refine buffer (r := |u|/2) h (by positivity) he ?_ hst (by linarith)
  rcases lt_or_gt_of_ne hu with h|h
  · right; rw [abs_of_neg h] at *; linarith
  · left; rw [abs_of_pos h] at *; linarith

/-- If the second score is close enough, all its nearby cuts are
close in rank metric to the threshold cut. -/
lemma catches (h : x.NormalLaw) (y : Score2 L)
    {u ε a : ℝ} (hu : u ≠ 0) (he : 0 < ε) (ha : 0 < a)
    (h₁ : a ≤ |u|/2) (h₂ : 2*a ≤ ε * (ε * (|u|/2) / 2))
    (d : dist x y ≤ ε*(a/2)) {v : ℝ}
    (hv : v ∈ Set.Icc (u-a/2) (u+a/2)) :
    rdist (x.ge u) (y.ge v) ≤ 4 * ε := by
  have h₃ : gap (x.ge (u+a)) (y.ge v) ≤ ε := by
    have hs : a/2 ≤ u+a-v := by linarith [hv.2]
    have g := x.gap_ge_mul_le y (by linarith : v ≤ u+a)
    rw [h.top, Real.sqrt_one, one_mul] at g
    exact le_of_mul_le_mul_right ((g.trans d).trans (by gcongr)) (by linarith)
  have h₄ : gap (y.ge v) (x.ge (u-a)) ≤ ε := by
    have hs : a/2 ≤ v-(u-a) := by linarith [hv.1]
    have g := y.gap_ge_mul_le x (by linarith : u-a ≤ v)
    rw [h.top, Real.sqrt_one, one_mul, dist_comm] at g
    exact le_of_mul_le_mul_right ((g.trans d).trans (by gcongr)) (by linarith)

  rw [rdist, show 4 * ε = ε+ε+(ε+ε) by ring]
  refine add_le_add ((gap_triangle ..).trans (add_le_add ?_ h₃))
    ((gap_triangle ..).trans (add_le_add h₄ ?_))
  all_goals
    refine (gap_le_rdist _ _).trans (cushion h hu he h₁ h₂ ?_ ?_ ?_) <;> linarith

end OAI.NumberTheory.Langlands.Score2.NormalLaw
