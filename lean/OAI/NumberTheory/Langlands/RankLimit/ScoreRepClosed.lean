module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Strong representatives are closed

If a family of L² scores can be approximated in scaled distance by strong representatives
then it is itself a strong representative. Indeed it has a weak limit; by the lower distance
bound this is approximated with the same tolerance; thus we get convergence also of norms.
-/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score2 (L i)} {F G : Score2 M}

lemma Rep.tendsto_dist (hf : R.Rep f F) (hg : R.Rep g G) :
    Tendsto (fun i => Real.sqrt (c i) * dist (f i) (g i)) U.f (𝓝 (dist F G)) :=
  hf.tendsto_d2 hg

private lemma norm_sq {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N] (F : Score2 N) :
    dist F 0 ^ 2 = F.pair F :=
  Score.d2_zero_sq _

lemma exists_rep_of_approx (R : RankLimit U L c M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g G, R.Rep g G ∧
      ∀ᶠ i in U.f, Real.sqrt (c i) * dist (f i) (g i) < ε) :
    ∃ F, R.Rep f F := by
  have bounded : U.SL2Bounded c f := by
    obtain ⟨g, G, hg, he⟩ := h 1 one_pos
    obtain ⟨B, hB⟩ := exists_gt (dist G 0)
    refine ⟨(1 + B)^2, ?_⟩
    filter_upwards [he, (hg.tendsto_dist R.rep_zero).eventually (ge_mem_nhds hB), R.nonneg]
      with i hi hi' hc
    have hd : Real.sqrt (c i) * dist (f i) 0 ≤ 1 + B := by
      refine (mul_le_mul_of_nonneg_left (dist_triangle _ (g i) _) (Real.sqrt_nonneg _)).trans ?_
      rw [mul_add]
      exact add_le_add hi.le hi'
    have hp := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) hd 2
    rwa [mul_pow, Real.sq_sqrt hc, norm_sq] at hp
  obtain ⟨F, hf⟩ := R.exists_weakRep bounded

  have norm : Tendsto (fun i => Real.sqrt (c i) * dist (f i) 0) U.f (𝓝 (dist F 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨g, G, hg, he⟩ := h (ε/3) (by positivity)
    have hd : dist F G ≤ ε/3 := by
      by_contra! hgt
      obtain ⟨_, hi, hi'⟩ := (he.and (hf.lower_d2 hg.weak hgt)).exists
      exact hi.not_ge hi'.le
    have hn := Metric.tendsto_nhds.mp (hg.tendsto_dist R.rep_zero) (ε/3) (by positivity)
    filter_upwards [he, hn] with i hi hi'
    have source : dist (Real.sqrt (c i) * dist (f i) 0)
        (Real.sqrt (c i) * dist (g i) 0) < ε/3 := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) (Real.sqrt_nonneg _)).trans_lt hi
    have target : dist (dist G 0) (dist F 0) ≤ ε/3 := by
      rw [dist_comm, Real.dist_eq]
      exact (abs_dist_sub_le _ _ _).trans hd
    exact (dist_triangle4 _ _ _ _).trans_lt
      ((add_lt_add_of_lt_of_le (add_lt_add source hi') target).trans_le (by linarith))
  refine ⟨F, hf.hasScore, ?_⟩
  rw [← norm_sq]
  refine (norm.pow 2).congr' ?_
  filter_upwards [R.nonneg] with i hi
  rw [mul_pow, Real.sq_sqrt hi, norm_sq]

lemma rep_of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ g G, R.Rep g G ∧ dist F G < ε ∧
      ∀ᶠ i in U.f, Real.sqrt (c i) * dist (f i) (g i) < ε) :
    R.Rep f F := by
  obtain ⟨F', hf⟩ := R.exists_rep_of_approx (f := f) (by
    intro ε hε
    obtain ⟨g, G, hg, _, hi⟩ := h ε hε
    exact ⟨g, G, hg, hi⟩)
  have : F' = F := by
    by_contra hne
    obtain ⟨g, G, hg, hd, hi⟩ := h _ (half_pos (dist_pos.mpr hne))
    have := le_of_tendsto (hf.tendsto_dist hg) (hi.mono fun _ he => he.le)
    linarith only [dist_triangle_right F' F G, this, hd]
  rwa [← this]

lemma Rep.stable (hf : R.Rep f F)
    (h : Tendsto (fun i => Real.sqrt (c i) * dist (f i) (g i)) U.f (𝓝 0)) :
    R.Rep g F := by
  apply rep_of_approx
  intro ε hε
  refine ⟨f, F, hf, by simpa, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  rw [dist_comm]
  exact hi

end OAI.NumberTheory.Langlands.RankLimit
