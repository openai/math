module

public import OAI.NumberTheory.Langlands.Cosparse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient

/-!
# Tape setup for contact

We compare any two full-phase tapes for the same motions (up to sparse
omissions), without requiring the same multiplier, bandwidth, etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve

/-- Braid comparing grades of A after H + B and after H. -/
def FundamentalCurve.Slots.braid {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    (S : Slots R G) (w : ℝ) (H A B : Profile G) :
    Mor (S.grade w (H + B) (H + B + A)).obj (S.grade w H (H + A)).obj :=
  S.gres w (H + B) (H + B + A) H (H + A)

namespace ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {L : ℝ} {t : Tape P L} (l : t.Label G)

/-- Tape and label realizing the same prime motions, with sparse omissions. -/
structure Speaks (m : PrimeMotion P G) : Prop where
  full : t.Full
  phase : ∃ n, l.Phase n ∧ (∀ᶠ p in cosparse, n.h p = m.h p)

structure RegularLsc (A : Profile G) : Prop where
  regular : l.Regular A
  lsc : LowerSemicontinuous A.toFun
/-- Broad braid, disjoint increments (touching allowed). -/
structure BraidOK (w : ℝ) (H A B : Profile G) : Prop where
  prior : l.RegularLsc H
  left : l.RegularLsc A
  right : l.RegularLsc B
  apart : A ⊓ B = 0
  broad : (H + B + A).mass < w

/-- Image from the B kernel to the A slot. In a disjoint broad braid,
this is just its range (at prior zero), using the canonical identification
of the grade with the slot. -/
def mark (w : ℝ) (A B : Profile G) : Sb (l.slots.slot w A).obj :=
  (l.eval w A).push ((t.T w).sat (l.kernel w B))

end ArithmeticIntersections.Tape.Label
end OAI.NumberTheory.Langlands
