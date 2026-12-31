module

public import OAI.NumberTheory.Langlands.RankLimit.Record
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps

/-!
# Working with Records
-/

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice M] [Ranked M]
    [∀ i, CutOK (L i)] [CutOK M]
    {R : RankLimit U L c M} {f g : ∀ i, Score (L i)} {F G : Score M}

public theorem Records.pair (hf : R.Records f F) (hg : R.Records g G) :
    Tendsto (fun i => c i * (f i).pair (g i)) U.f (𝓝 (F.pair G)) := by
  obtain ⟨_, ha, ha'⟩ := hf.rep
  obtain ⟨_, hb, hb'⟩ := hg.rep
  refine (ha.tendsto_pair hb).congr' ?_
  filter_upwards [ha', hb'] with i ha hb
  rw [ha, hb]

public theorem Records.mean (hf : R.Records f F) :
    Tendsto (fun i => c i * (f i).mean) U.f (𝓝 F.mean) := by
  obtain ⟨_, ha, ha'⟩ := hf.rep
  refine ha.weak.tendsto_mean.congr' ?_
  filter_upwards [ha'] with i ha
  rw [ha]

public theorem Records.inf (hf : R.Records f F) (hg : R.Records g G) :
    R.Records (fun i => f i ⊓ g i) (F ⊓ G) := by
  obtain ⟨_, ha, ha'⟩ := hf.rep
  obtain ⟨_, hb, hb'⟩ := hg.rep
  refine (ha.inf hb).records.congr ?_
  filter_upwards [ha', hb'] with i ha hb
  rw [← ha, ← hb]
  rfl

public theorem records_ind (R : RankLimit U L c M) (x) :
    R.Records (fun i => .ind (x i)) (.ind (R x)) :=
  (R.rep_ind x).records

public theorem records_constant (R : RankLimit U L c M) (a) :
    R.Records (fun _ => .constant a) (.constant a) :=
  (R.rep_constant tendsto_const_nhds).records

end OAI.NumberTheory.Langlands.RankLimit
