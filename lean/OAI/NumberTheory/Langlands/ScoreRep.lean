module

public import OAI.NumberTheory.Langlands.ScoreLimit
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Strong representatives of square-integrable scores
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

/-- Uniform bound on second moments (in rescaled length units). -/
def UFrame.SL2Bounded (U : UFrame I) (c : I → ℝ) (f : ∀ i, Score2 (L i)) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U.f, c i * (f i).pair (f i) ≤ C

namespace RankLimit

variable {U : UFrame I} {c : I → ℝ} {M : Type*} [CompleteLattice M] [Ranked M]

/-- Level convergence plus convergence of second moments (in limit length units).
This captures the tight part of the square metric ultralimit. -/
structure Rep (R : RankLimit U L c M) (f : ∀ i, Score2 (L i)) (F : Score2 M) : Prop where
  hasScore : R.HasScore (fun i => f i) F
  moment : Tendsto (fun i => c i * (f i).pair (f i)) U.f (𝓝 (F.pair F))

namespace Rep

variable {R : RankLimit U L c M} {f : ∀ i, Score2 (L i)} {F G : Score2 M}

lemma unique (h : R.Rep f F) (h' : R.Rep f G) : F = G :=
  Score2.toScore_injective (h.hasScore.unique h'.hasScore)


lemma sl2Bounded (h : R.Rep f F) : U.SL2Bounded c f := by
  obtain ⟨C, hC⟩ := exists_gt (F.pair F)
  exact ⟨C, h.moment.eventually (ge_mem_nhds hC)⟩

end Rep

end RankLimit
end OAI.NumberTheory.Langlands
