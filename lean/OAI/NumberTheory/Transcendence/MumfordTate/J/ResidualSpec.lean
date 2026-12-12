module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualBase
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameSpec


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

class ResidualAlgorithm : Prop where
  gen : Can (
    ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ
    INPUT (G : Model n) (μ : Cochar n qbar) (c : Cover G) (μ' : Cochar (Fin c.m) qbar),
    ALL (_ : Generating G μ) (_ : c.IsMaximal μ) (_ : c.IsLift μ μ'),
    FIND b : ℕ,
      ∀ {K : IntermediateField ℚ ℂ} (ρ : GK K →* GL n ZHat) (p : Nat.Primes),
      b < p.val → IsRep G ρ → c.ModGood p → Tame c μ' ρ p → RB G ρ p 2 → ResidualPlus c ρ p)

end OAI.NumberTheory.Transcendence.MumfordTate.J
