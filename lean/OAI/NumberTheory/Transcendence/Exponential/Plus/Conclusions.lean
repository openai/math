module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Curves.Loop
public import OAI.NumberTheory.Transcendence.Groups.Motion.Independent

/-!
# Conclusions for motivic systems

With the period matrix P and Betti group G of a system (sum of a list
of generators), the conclusions of thm:main of paper four; also, for
prop:cofinal, the conclusion that this system admits a loop presentation.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Groups Curves Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-- The Betti group is connected; the torsor through P has an algebraic
basepoint, and the character obstruction theorem holds. -/
structure CharacterConclusion (G : Subgroup (GL n ℂ)) (P : GL n ℂ) : Prop where
  connected : ZConnected (G : Set (GL n ℂ))
  trivialization : ∃ p : G, IsRationalPoint qbar (P * p.val⁻¹)
  obstruction : TorsorCharObstruction G P

def LoopConclusion (G : Subgroup (GL n ℂ)) (P : GL n ℂ) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
    ∃ X : RSys qbar (↥(Set.univ : Set Nat.Primes) × ↥(GK K)) n,
      X.P = P ∧ HasLoopPresentation X ∧
      IndependentResidual G (fun p σ => X.T (⟨p, Set.mem_univ _⟩, σ))

end OAI.NumberTheory.Transcendence.Exponential
