module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection

/-!
# Generic jets

A jet on a packet (tape or slot, at an eligible profile) is a **lifted** cut: it contains
the denominator `port.D`, i.e. the cylinder of the profile kernel. Tensor order as in the
Kernel API: **coefficient first**.

Rather than defining the cut via an infinite lattice operation over all sections of a
given cut, we use a universal criterion against all finite-width approximants. This works
on the whole core. On codes of slope bounded below one can compute at a single sufficiently
broad width. The general case follows by continuity on the core (note: sections themselves
need not be continuous).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G) (m : Sample P G) (port : Port L)

/-- Local abbreviation to keep the API independent of the phase-to-kernel theorem. -/
abbrev jetSource : KernelSource R G where
  toTapeSource := t.toTapeSource
  ker := l.kernel

/-- Section values plus packet denominator. Used at nonnegative widths only. -/
def baseImage (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut) :
    (C.tensor (port.S t w)).Cut :=
  (C.gen ◁ₐ port.evG t w).push ((jetSource l).sections m w C Y) ⊔ port.D l w f C

/-- A finite-width approximant, pulled back by radix. -/
def approx (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut)
    (p : Nat.Primes) (w' : ℝ) : (C.tensor (port.S t w)).Cut :=
  (C.gen ◁ₐ port.radG t p w w').pull (baseImage l m port w' f C Y)

/-- Defining criterion: expected rank and all directed gap bounds.
In the hypotheses of the generic jet API this has a unique solution. -/
structure IsJet (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut)
    (X : (C.tensor (port.S t w)).Cut) : Prop where
  rank : rk X = rk (port.D l w f C) + t.mult * f.mass * rk Y
  bound : ∀ Z, m.Core C Z → ∀ p ∈ t.uses, ∀ w', w ≤ w' → 0 ≤ w' →
    gap (approx l m port w f C Z p w') X ≤ t.mult * f.mass * gap Z Y

open Classical in
/-- Jet (default top). Used when the profile `port.Fits`. -/
def jet (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut) :
    (C.tensor (port.S t w)).Cut :=
  if h : ∃ X, IsJet l m port w f C Y X then h.choose else ⊤

/-- Lifted jet grade for `a ≤ b`. Its denominator is `port.D l w b C`. -/
def layer (w : ℝ) (a b : Profile G) (C : R.Bundle) (Y : C.Cut) :
    (C.tensor (port.S t w)).Cut :=
  jet l m port w b C Y ⊓ port.D l w a C

/-- Whole-slot jet (zero denominator), any width. -/
abbrev slotJet (B : Box L) (w : ℝ) (C : R.Bundle) (Y : C.Cut) :
    (C.tensor (t.S B w)).Cut :=
  jet l m (.slot B) w B.profile C Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
