module

public import OAI.NumberTheory.Langlands.Search.Tile.Finite
public import OAI.NumberTheory.Langlands.Search.Tile.Income

/-! Interface between packing and schedule construction. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology

/-- Scheduling across scales.

Given one meter per index (before scales are chosen), for each positive
number of blocks we can staff the search at the sampled scales with an
acceptable cost budget. Overhead tends to zero as the number of blocks
increases.
-/
def Scheduling : Prop :=
  ∀ {I : Type} (d : Setup I)
    {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    (w : ∀ i, World d.g (d.n i) (L i)) (J : ∀ i, Meter (L i)),
    (∀ i, (w i).c = d.c) → (∀ᶠ i in d.U.f, (w i).OK) →
    ∃ allowance : ℕ → ℝ, Tendsto allowance atTop (𝓝 0) ∧
      ∀ k, 0 < k → ∀ᶠ x in d.W.f,
        ∃ K : Kits d.g (d.n x.2) k, K.Tuned (w x.2) (d.cfg x) ∧
          K.Flush ∧ K.Budget (w x.2) (J x.2) (allowance k)

end OAI.NumberTheory.Langlands.Search.Tile
