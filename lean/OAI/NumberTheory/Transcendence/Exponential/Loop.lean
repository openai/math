module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Curves Matrix Groups Arith

/-- Character obstruction theorem for loop-presented systems. -/
def LoopTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (S : Set Nat.Primes) (_ : Sᶜ.Finite)
    {n : Type} [Fintype n] [DecidableEq n]
    (X : RSys qbar (↥S × ↥(GK K)) n),
    PathGenerated X →
    ∀ G : Subgroup (GL n ℂ),
      ZClosed (G : Set (GL n ℂ)) → ZConnected (G : Set (GL n ℂ)) →
      DefinedOver ℚ (G : Set (GL n ℂ)) → ResidualBoundedIndex G S X.T →
      TorsorCharObstruction G X.P

/-- Growing degree bound and branches for loop-presented systems. -/
def LoopGrowing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (S : Set Nat.Primes)
    {n : Type} [Fintype n] [DecidableEq n]
    (X : RSys qbar (↥S × ↥(GK K)) n),
    PathGenerated X →
    ∀ p : GL n ℂ, IsRationalPoint qbar (X.P * p⁻¹) →
    ∀ {ι : Type} [Finite ι] (x : ι → ℂ),
      (∀ i, IsAlgebraic (matrixField qbar p) (x i)) →
      HasGrowingMeasure x ∧ HasGrowingBranchMeasure x

end OAI.NumberTheory.Transcendence.Exponential
