module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs

/-!
# Path character obstruction

A stronger setting for the loop-system theorem of paper 4.
We need tensor generation from path systems, and only motion
(not bounded index or residual independence).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Groups Curves

/-- Comparison is generic in its torsor; only characters can explain
exponential dependencies. Both statements for all scales. -/
def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P

end OAI.NumberTheory.Transcendence.Exponential
