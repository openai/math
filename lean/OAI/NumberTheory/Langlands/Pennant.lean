module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Pennants

An output of one-interval renewal: like a phased restriction family
with a shifted width origin. By convention `w` is an external width
parameter and the actual width for reading a tape (or slot)
is `w+` the shift. This actual width must be positive to compare tapes.

A map includes components on slots, for test profiles in boxes
(by this we mean `l.SlotOK 0 f` on the reference label; equivalently:
regular lsc profiles fitting in a box). The components are available
even at negative widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Full phase of multiplier one. -/
structure UnitPhase (l : t.Label G) (m : PrimeMotion P G) : Prop extends l.Phase m where
  full : t.Full
  mult : t.mult = 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

variable {R : Arith}

/-- One shifted tape with labels. -/
structure Pennant (P : PrimePlaces R) (L : ℝ) (G : Type) where
  tape : Tape P L
  label : tape.Label G
  shift : ℝ

namespace Pennant

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable (X : Pennant P L G)

abbrev T (w : ℝ) : R.Bundle := X.tape.T (w + X.shift)

abbrev slot (w : ℝ) := X.label.slots.slot (w + X.shift)

abbrev eval (w : ℝ) (f : Profile G) : Mor (X.T w).obj (X.slot w f).obj :=
  X.label.eval _ f

abbrev res (w : ℝ) (f g : Profile G) :
    Mor (X.slot w f).obj (X.slot w g).obj :=
  X.label.slots.res _ f g

abbrev rad (p : Nat.Primes) (u w : ℝ) (f : Profile G) :
    Mor (X.slot u f).obj (X.slot w f).obj :=
  X.label.slots.rad p _ _ f

/-- Valid relative to a reference unit phase; in particular
has all the radices of the reference. -/
structure Valid (_l : t.Label G) (m : PrimeMotion P G) : Prop extends X.label.UnitPhase m where
  uses : X.tape.uses = t.uses

/-- Arrows on tapes and slots. -/
structure Map (Y : Pennant P L G) where
  tape (w : ℝ) : Mor (X.T w).obj (Y.T w).obj
  slot (w : ℝ) (f : Profile G) : Mor (X.slot w f).obj (Y.slot w f).obj

variable {X} {Y : Pennant P L G}

/-- Map conditions relative to a reference label. -/
structure Map.Valid (a : X.Map Y) (l : t.Label G) : Prop where
  eval {w f} : 0 < w + X.shift → 0 < w + Y.shift → l.SlotOK 0 f →
    X.eval w f ≫ₐ a.slot w f = a.tape w ≫ₐ Y.eval w f
  rad {p u w f} : p ∈ t.uses → u ≤ w → l.SlotOK 0 f →
    X.rad p u w f ≫ₐ a.slot w f = a.slot u f ≫ₐ Y.rad p u w f
  res (w) {f g} : l.SlotOK 0 f → l.SlotOK 0 g → g ≤ f →
    X.res w f g ≫ₐ a.slot w g = a.slot w f ≫ₐ Y.res w f g

end Pennant
end OAI.NumberTheory.Langlands.FundamentalCurve
