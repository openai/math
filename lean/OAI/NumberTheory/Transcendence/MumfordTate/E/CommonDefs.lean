module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure
public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs

/-!
# Interfaces from common rational monodromy

For a class of systems satisfying the geometric closure and measurement
hypotheses, §E's argument for the common rational group gives these two outputs.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups

/-- For use in section G. -/
def CommonTheorem : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit), GeoClosed geo →
    M.Measures geo t M.trivialAppend → CommonEtAll geo

/-- For use in applications of paper 4. -/
def MotionAll (geo : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n), geo K X →
    ∀ (ℓ : Nat.Primes) (S : Set Nat.Primes),
      Motion (X.etGroup ℓ) S (fun z => X.rho z.1.val z.2)

def MotionTheorem : Prop :=
  ∀ (geo : GeoPred) (t : Sys ⊥ Unit), GeoClosed geo →
    M.Measures geo t M.trivialAppend → MotionAll geo

end OAI.NumberTheory.Transcendence.MumfordTate.E
