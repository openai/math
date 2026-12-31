module

public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Strong convergence of scores
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice M] [Ranked M]

/-- Version of `Rep` for scores (eventually in L²). -/
structure Records (R : RankLimit U L c M) (f : ∀ i, Score (L i)) (F : Score M) : Prop where
  l2 : F.L2
  hasScore : R.HasScore f F
  stages : ∀ᶠ i in U.f, (f i).L2
  moment : Tendsto (fun i => c i * (f i).pair (f i)) U.f (𝓝 (F.pair F))

variable {R : RankLimit U L c M} {f g : ∀ i, Score (L i)} {F : Score M}

theorem Rep.records {g : ∀ i, Score2 (L i)} {G : Score2 M} (hg : R.Rep g G) :
    R.Records (fun i => g i) G :=
  ⟨G.l2, hg.hasScore, .of_forall fun i => (g i).l2, hg.moment⟩

theorem Records.congr (hf : R.Records f F) (h : ∀ᶠ i in U.f, f i = g i) :
    R.Records g F := by
  refine ⟨hf.l2, hf.hasScore.congr h, ?_, hf.moment.congr' ?_⟩
  · filter_upwards [hf.stages, h] with i hi hi'
    rwa [← hi']
  filter_upwards [h] with i hi
  rw [hi]

theorem Records.rep [∀ i, CutOK (L i)] (hf : R.Records f F) :
    ∃ g : ∀ i, Score2 (L i),
      R.Rep g ⟨F, hf.l2⟩ ∧ ∀ᶠ i in U.f, (g i).toScore = f i := by
  have : ∀ i, Nonempty (Score2 (L i)) :=
    fun _ => ⟨⟨_, (Score.bounded_constant 0).l2⟩⟩
  have h : ∀ᶠ i in U.f, ∃ x : Score2 (L i), x.toScore = f i :=
    hf.stages.mono fun i hi => ⟨⟨_, hi⟩, rfl⟩
  obtain ⟨g, hg⟩ := U.eventually_exists.mp h
  have hr := hf.congr (g := fun i => g i) (hg.mono fun _ hi => hi.symm)
  exact ⟨_, ⟨hr.hasScore, hr.moment⟩, hg⟩

end OAI.NumberTheory.Langlands.RankLimit
