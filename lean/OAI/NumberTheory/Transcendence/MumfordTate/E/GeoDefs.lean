module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.EtGeo

/-!
# Rational monodromy in a geometric class

Here is the qualitative conclusion of Theorem E at the stage of an
abstract geometric class. The theorem for actual systems will specialize
this predicate. We work in all integral frames: equivalently, arbitrary
adelically stable Betti lattice and basis.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix

/-- Qualitative conclusions on all integral representations in the
étale-only category. Also includes integralizability on that category,
hence existence of lattices for the statement. -/
structure GeometricTheorem (geo : GeoPred) : Prop where
  integralizable {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : EtSys K n) :
    EtGeo geo K X → Integralizable X.T
  conclusion {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : EtSys K n)
    (h : EtGeo geo K X) (ρ : GK K →* GL n ZHat)
    (hρ : ∀ p γ, X.T (p, γ) = realize ρ p γ) :
    Conclusion ρ

end OAI.NumberTheory.Transcendence.MumfordTate.E
