module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.ImageDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleDefs

/-!
# Assembling the adelic algorithm

Two final steps:
* spread and Lang
* after fixing the bad set and getting the finite congruence for
  coloring, find a sufficient depth and the output rows, prove
  the formulas, commensurability and openness criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
  {K : IntermediateField ℚ ℂ}

structure SpreadAt (c : Cover G) (b : ℕ) : Prop where
  spread : c.Spread b
  mod_good (p : Nat.Primes) (hp : b < p.val) : c.ModGood p
  surj (p : Nat.Primes) (hp : b < p.val) : c.BoundarySurjective p

class SpreadAlgorithm : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G)
      (μ : Cochar n qbar) (ν : Cochar (Fin c.m) qbar),
      ALL (_ : c.Good) (_ : G.Reduced) (_ : c.H.Reduced)
          (_ : Generating G μ) (_ : Generating c.H ν),
        FIND b : ℕ, ∀ a ≥ b, SpreadAt c a)

structure Ready (c : Cover G) (ρ : GK K →* GL n ZHat) (d b : ℕ) : Prop where
  good : c.Good
  rep : IsRep G ρ
  dim (p : Nat.Primes) :
    slopeDim p (G.group ℤ_[p]) = d ∧ slopeDim p (localRep ρ p).range = d
  spreadAt : SpreadAt c b
  unram (p : Nat.Primes) (hp : b < p.val) : UnramifiedAt ρ p
  generated (p : Nat.Primes) (hp : b < p.val) : GeneratedAt c ρ p

class RowsAlgorithm : Prop where
  can : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G) (d b : ℕ) (P : Palette c),
      ALL (K : IntermediateField ℚ ℂ) [NumberField K]
        (ρ : GK K →* GL n ZHat)
        (h : Ready c ρ d b) (_ : P.Valid b ρ),
      E.rhoData ρ ⟶ₑ
      FIND z : ℕ × List (Row c),
        ImageDescription ρ c b z.1 z.2 ∧ AdelicComparison ρ c ∧
          (AdelicOpen G ρ ↔ Function.Injective
            ((G.group ℂ).subtype.comp h.good.iso.toIsHom.hom)))

end OAI.NumberTheory.Transcendence.MumfordTate.J
