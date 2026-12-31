module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.RankLimit.HasScore.ScoreLimitOps
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Operations with strong representatives
-/

public section

open Filter MeasureTheory Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score2 (L i)} {F G : Score2 M}

lemma rep_constant (R : RankLimit U L c M) {a : I → ℝ} {b : ℝ}
    (ha : Tendsto a U.f (𝓝 b)) :
    R.Rep (fun i => Score2.constant (a i)) (Score2.constant b) := by
  apply HasScore.rep_bounded (R.hasScore_constant ha)
  obtain ⟨l,hl⟩ := exists_lt b
  obtain ⟨u,hu⟩ := exists_gt b
  refine ⟨l, u, ?_⟩
  filter_upwards [ha.eventually (Icc_mem_nhds hl hu)] with i hi
  exact ⟨Score.constant_mono hi.1, Score.constant_mono hi.2⟩

lemma rep_zero (R : RankLimit U L c M) : R.Rep (fun _ => 0) 0 :=
  R.rep_constant tendsto_const_nhds

lemma rep_ind (R : RankLimit U L c M) (x : ∀ i, L i) :
    R.Rep (fun i => Score2.ind (x i)) (Score2.ind (R x)) := by
  apply HasScore.rep_bounded (R.hasScore_ind x)
  refine ⟨0,1, .of_forall fun i => ?_⟩
  refine ⟨(Score.ge_eq_top ..).mp ?_, (Score.gt_eq_bot ..).mp ?_⟩
  · simp
  · simp

namespace Rep

lemma add (hf : R.Rep f F) (hg : R.Rep g G) :
    R.Rep (fun i => f i + g i) (F + G) := by
  refine ⟨hf.hasScore.add hg.hasScore, ?_⟩
  rw [Score2.toScore_add, Score.add_pair_self F.l2 G.l2]
  refine ((hf.moment.add hg.moment).add ((hf.tendsto_pair hg).const_mul 2)).congr fun i => ?_
  rw [Score2.toScore_add, Score.add_pair_self (f i).l2 (g i).l2]
  ring

lemma scale (hf : R.Rep f F) {t : I → ℝ} {a : ℝ} (ht : Tendsto t U.f (𝓝 a)) :
    R.Rep (fun i => (f i).scale (t i)) (F.scale a) := by
  refine ⟨hf.hasScore.scale ht, ?_⟩
  have hs := ht.max (tendsto_const_nhds (x := 0))
  rw [Score2.toScore_scale, ← Score.scale_max_zero, Score.scale_pair _ _ (le_max_right ..),
    Score.pair_scale _ _ (le_max_right ..)]
  refine (hs.mul (hs.mul hf.moment)).congr fun i => ?_
  rw [Score2.toScore_scale, ← Score.scale_max_zero, Score.scale_pair _ _ (le_max_right ..),
    Score.pair_scale _ _ (le_max_right ..)]
  ring

lemma addConst (hf : R.Rep f F) {t : I → ℝ} {a : ℝ} (ht : Tendsto t U.f (𝓝 a)) :
    R.Rep (fun i => (f i).addConst (t i)) (F.addConst a) := by
  have hu : (fun i => (f i).addConst (t i)) = (fun i => f i + Score2.constant (t i)) :=
    funext fun _ => Score2.toScore_injective (Score.addConst_eq_add ..)
  have hv : F.addConst a = F + Score2.constant a :=
    Score2.toScore_injective (Score.addConst_eq_add ..)
  rw [hu,hv]
  exact hf.add (R.rep_constant ht)

private lemma binary_sel (hf : R.Rep f F) (hg : R.Rep g G)
    {u : ∀ i, Score2 (L i)} {V : Score2 M} (hl : R.HasScore (fun i => u i) V)
    {p : ℝ × ℝ → ℝ} (hc : Continuous p) (hd : ∀ x, p x = x.1 ∨ p x = x.2)
    (a : (F.pairGrid G).Realizes V p)
    (b : ∀ i, ((f i).pairGrid (g i)).Realizes (u i) p) :
    R.Rep u V := by
  refine ⟨hl, ?_⟩
  rw [a.pair a, Score.law_pairGrid]
  have q := hf.quadratic hg (p := fun x => p x * p x) (hc.mul hc) (by
    refine ⟨1, fun x => ?_⟩
    rw [abs_of_nonneg (mul_self_nonneg _)]
    rcases hd x with h | h <;> rw [h] <;> linarith only [sq_nonneg x.1, sq_nonneg x.2])
  refine q.congr fun i => ?_
  rw [(b i).pair (b i), Score.law_pairGrid]

lemma sup (hf : R.Rep f F) (hg : R.Rep g G) : R.Rep (fun i => f i ⊔ g i) (F ⊔ G) :=
  hf.binary_sel hg (hf.hasScore.sup hg.hasScore) (continuous_fst.max continuous_snd)
    (fun _ => max_choice ..) ((F.realizes_fst G).sup (F.realizes_snd G))
    (fun i => ((f i).realizes_fst (g i)).sup ((f i).realizes_snd (g i)))

lemma inf (hf : R.Rep f F) (hg : R.Rep g G) : R.Rep (fun i => f i ⊓ g i) (F ⊓ G) :=
  hf.binary_sel hg (hf.hasScore.inf hg.hasScore) (continuous_fst.min continuous_snd)
    (fun _ => min_choice ..) ((F.realizes_fst G).inf (F.realizes_snd G))
    (fun i => ((f i).realizes_fst (g i)).inf ((f i).realizes_snd (g i)))

end Rep
end OAI.NumberTheory.Langlands.RankLimit
