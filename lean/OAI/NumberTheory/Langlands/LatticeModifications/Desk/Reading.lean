module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Defs

/-!
# Reading symbolic certificates on a tester
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk

open Collapse Lab

variable {P : Desk}

variable (P) (D : TriCat) (S : P.E → D → Prop) (χ : D → P.Poly)

/-- Rules needed to interpret the scripts. -/
structure Laws : Prop extends ReadLaw D S P.v χ where
  apart {d e} : P.apart d e → ∀ X, S d X → S e X → χ X = 0
  line {d h} : P.trivialOn d h → ∀ X, S d X → Euler.diff (P.deriv h) (χ X) = 0

/-- Measurement by formulas, on the scalar support. -/
structure Reads (s : P.Script) (Q : D → P.Poly) : Prop where
  add : D.AddOn (S P.top) Q
  piece {d a} : (d,a) ∈ s → ∀ X, S d X → Q X = Euler.diff a (χ X)

end OAI.NumberTheory.Langlands.LatticeModifications.Desk
