module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action

/-!
# Sen's theorem on potential unramifiedness of Cp-trivial representations

Statement for assembly (toward PotentialMonodromy for P1).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

/-- A continuous finite-dimensional p-adic representation of an open subgroup
of the absolute Galois group of Qp admitting Cp-trivializations (for all embeddings
of its coefficient field) becomes unramified on a smaller open subgroup. -/
def Theorem : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (G : OpenSubgroup (GQp p))
    {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n E),
    Continuous ρ →
    (∀ σ : E →ₐ[ℚ_[p]] ℂ_[p], ∃ Y : Matrix n n ℂ_[p],
      IsUnit Y ∧ ∀ g : G, (ρ g).map σ * (g.val • Y) = Y) →
    ∃ (H : OpenSubgroup (GQp p)) (_ : H ≤ G),
      ∀ g : G, g.val ∈ H → g.val ∈ inertia p → ρ g = 1

end OAI.NumberTheory.Transcendence.Arith.Local.Sen
