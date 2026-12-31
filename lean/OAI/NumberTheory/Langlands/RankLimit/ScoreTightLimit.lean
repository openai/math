module

public import OAI.NumberTheory.Langlands.UFrame.ScoreUI
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepClosed
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment

/-!
# Bounded and tight limits

* Moment consequences using `Score` rather than `Score2`, for uniformly bounded ranges.
* If a sequence of L² scores is uniformly L² approximable by bounded scores then it
  has a strong limit.
-/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {R : RankLimit U L c M}
  {f g : ∀ i, Score (L i)} {F G : Score M}

namespace HasScore

lemma rep_of_sBounded (hf : R.HasScore f F) (bf : U.SBounded f) :
    ∃ g G, R.Rep g G ∧ (∀ᶠ i in U.f, (g i).toScore = f i) ∧ G.toScore = F := by
  classical
  let g i : Score2 (L i) := if h : (f i).L2 then ⟨_,h⟩ else 0
  let G : Score2 M := ⟨_, (hf.bounded bf).l2⟩
  obtain ⟨a,b,h⟩ := bf
  have eq : ∀ᶠ i in U.f, (g i).toScore = f i := by
    filter_upwards [h] with i hi
    have hbi : (f i).Bounded := ⟨_, _, hi⟩
    simp [g, hbi.l2]
  refine ⟨g, G, ?_, eq, rfl⟩
  apply HasScore.rep_bounded (hf.congr (eq.mono fun _ hi => hi.symm))
  refine ⟨a,b, ?_⟩
  filter_upwards [eq, h] with i hi hi'
  rwa [hi]

lemma mean_bounded (hf : R.HasScore f F) (bf : U.SBounded f) :
    Tendsto (fun i => c i * (f i).mean) U.f (𝓝 F.mean) := by
  obtain ⟨_,_,h,h',rfl⟩ := hf.rep_of_sBounded bf
  apply h.weak.tendsto_mean.congr'
  filter_upwards [h'] with i hi
  rw [hi]

lemma pair_bounded (hf : R.HasScore f F) (hg : R.HasScore g G)
    (bf : U.SBounded f) (bg : U.SBounded g) :
    Tendsto (fun i => c i * (f i).pair (g i)) U.f (𝓝 (F.pair G)) := by
  obtain ⟨_,_,h,h',rfl⟩ := hf.rep_of_sBounded bf
  obtain ⟨_,_,k,k',rfl⟩ := hg.rep_of_sBounded bg
  apply (h.tendsto_pair k).congr'
  filter_upwards [h', k'] with i hi ki
  rw [hi, ki]

lemma d1_bounded (hf : R.HasScore f F) (hg : R.HasScore g G)
    (bf : U.SBounded f) (bg : U.SBounded g) :
    Tendsto (fun i => c i * (f i).d1 (g i)) U.f (𝓝 (F.d1 G)) := by
  obtain ⟨_,_,h,h',rfl⟩ := hf.rep_of_sBounded bf
  obtain ⟨_,_,k,k',rfl⟩ := hg.rep_of_sBounded bg
  apply (h.weak.tendsto_d1 k.weak).congr'
  filter_upwards [h', k'] with i hi ki
  rw [hi, ki]

lemma d2_bounded (hf : R.HasScore f F) (hg : R.HasScore g G)
    (bf : U.SBounded f) (bg : U.SBounded g) :
    Tendsto (fun i => Real.sqrt (c i) * (f i).d2 (g i)) U.f (𝓝 (F.d2 G)) := by
  obtain ⟨_,_,h,h',rfl⟩ := hf.rep_of_sBounded bf
  obtain ⟨_,_,k,k',rfl⟩ := hg.rep_of_sBounded bg
  apply (h.tendsto_d2 k).congr'
  filter_upwards [h', k'] with i hi ki
  rw [hi, ki]

end HasScore

lemma exists_rep_of_tight (R : RankLimit U L c M) {f : ∀ i, Score2 (L i)}
    (hf : U.STight c f) : ∃ F, R.Rep f F := by
  classical
  apply R.exists_rep_of_approx
  intro ε hε
  obtain ⟨C, hC⟩ := hf ε hε
  let P (i) (g : Score2 (L i)) := g.InRange (-C) C ∧ Real.sqrt (c i) * dist (f i) g < ε
  let g i : Score2 (L i) := if h : ∃ g, P i g then h.choose else 0
  have h : ∀ᶠ i in U.f, P i (g i) := by
    filter_upwards [hC] with i hi
    change ∃ g, P i g at hi
    simpa only [g, dite_eq_left hi] using hi.choose_spec
  obtain ⟨G, hg⟩ := R.exists_rep_bounded (f := g) ⟨_, _, h.mono fun _ hi => hi.1⟩
  exact ⟨g, G, hg, h.mono fun _ hi => hi.2⟩

end OAI.NumberTheory.Langlands.RankLimit
