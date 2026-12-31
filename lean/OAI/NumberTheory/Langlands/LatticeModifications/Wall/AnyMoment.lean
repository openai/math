module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WardenActual

/-!
# Actual locus fixes retained exact markings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Filter Rain

variable {R : Roster} {S : Shape R} {D : Setting R}

namespace Clasp

/-- At the given partial marking precision, actual attainability already
at any prescribed exact lift of the retained markings (on a full raw lift). -/
def AnyMoment (c : Clasp S) (O : Screen D S) (e : (O.level : ℕ∞) ≤ c.l)
    (B : Set R.I) : Prop :=
  ∀ (P : Prism R.k) (y : c.markedSpace O e P.R) (i), c.rel P i y.1.2 → ∀ d,
    (point y P.star ∈ c.actualLocus O e d ↔
      ∃ j ∈ (R.aim B).ker, O.reading.pick (j • i) (D.plaques.diagram d) = y.1.1)

end Clasp

def HighNoon (S : Shape R) : Prop :=
  ∀ {D : Setting R} {O : Screen D S}, O.Valid → ∀ (B : Set R.I) (a : ℕ),
    ∀ᶠ q in Eon.high, ∀ (h : q.Valid (S.arrow B) a) (e : (O.level : ℕ∞) ≤ q.l),
      h.brooch.AnyMoment O e B

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
