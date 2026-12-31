module

public import OAI.NumberTheory.Langlands.Fock.Pair
public import OAI.NumberTheory.Langlands.Fock.Reel
public import OAI.NumberTheory.Langlands.Heart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pairability for a family of reels

Use sine length at a chosen floor. Good readings are triangle charges
bounded on the whole active category, scaling for every reel (not just
the chosen one).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
variable {S : TriCat.{0}}

namespace Price

def beltAngle (p t : ℝ) : ℝ := p + 1/2 + Real.arctan t / Real.pi

def belt (P : Price S) (p : ℝ) : Fock.Belt (P.heart p) where
  deg X := -turnRe p (P.Z X.1)
  mass X := P.mass X.1
  hi t X := P.Ge (beltAngle p t) X.1
  lo t X := P.Low (beltAngle p t) X.1

end Price

namespace Fock
variable {E : Ac.{0}} [Abel E] {Λ : Type}

def reelDuo (r : Length E ℝ) (A : Λ → Reel E S) (l : Λ)
    (P : Price S) (h : (A l).Preserves P) (p : ℝ) :
    Duo E (P.heart p) S where
  op := (A l).heart P h p
  rankE := r
  rankT := P.sine p
  belt := P.belt p
  mark X := X.1
  Good := GoodReading r A P

end Fock
end OAI.NumberTheory.Langlands
