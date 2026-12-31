module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Bus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Stability on common boxes (`fc:M:stable-cut`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Finite family on common bandwidth; offsets vary. -/
structure Roster (P : PrimePlaces R) (L : ℝ) (G ι : Type) where
  motion : PrimeMotion P G
  tape : ι → Tape P L
  label : ∀ i, (tape i).Label G
  coeff : ι → R.Bundle
  offset : ι → ℝ

namespace Roster

variable (r : Roster P L G ι)
variable (B : Box L)

abbrev slot (w) (i : ι) := (r.tape i).S B (w + r.offset i)
abbrev piece (w) (i : ι) := (r.coeff i).tensor (r.slot B w i)

/-- Slot array at simultaneous width `w`. -/
abbrev S (w : ℝ) : R.Bundle := bus (r.piece B w)

abbrev incl (w) (i : ι) : Mor (r.piece B w i).obj (r.S B w).obj :=
  bipro.incl (fun j => (r.piece B w j).obj) i

/-- Simultaneous radix. -/
def rad (p : Nat.Primes) (u w) : Mor (r.S B u).obj (r.S B w).obj :=
  bipro.map (fun i => (r.coeff i).obj ◁ₐ (r.tape i).radS p B _ _)

abbrev radial (p : Nat.Primes) (u w) := (r.S B u).map _ (r.rad B p u w)

/-- Assemble a cut from individual slot cuts. -/
def pack (w) (U : ∀ i, (r.slot B w i).Cut) : (r.S B w).Cut :=
  Finset.univ.sup fun i =>
    ((r.piece B w i).map (r.S B w) (r.incl B w i)).push ((tLeft (r.coeff i).gen).sub (U i))

/-- Simultaneous mask summand. -/
def mask (w) (E : Set (TimeGroup G)) : (r.S B w).Cut :=
  r.pack B w (fun i => (r.label i).mask B _ E)

/-- Preserved by mask projectors, i.e. split with respect to every
mask and its complement. -/
def Splits (w) (U : (r.S B w).Cut) : Prop :=
  ∀ E, MeasurableSet E → U ⊓ r.mask B w E ⊔ U ⊓ r.mask B w Eᶜ = U

/-- Stable family. -/
structure Stable (U : ∀ w, (r.S B w).Cut) : Prop where
  splits (w) : r.Splits B w (U w)
  rad {p u w} : p ∈ r.motion.retained → u ≤ w →
    (r.radial B p u w).push (U u) = U w

open _root_.MeasureTheory

def Reads (w) (U : (r.S B w).Cut) (ν : Measure (TimeGroup G)) : Prop :=
  ∀ E, MeasurableSet E → ν E = ENNReal.ofReal (rk (U ⊓ r.mask B w E))

open Classical in
def dial (w) (U : (r.S B w).Cut) : Measure (TimeGroup G) :=
  if h : ∃ ν, r.Reads B w U ν then h.choose else 0

def M (w) (U : (r.S B w).Cut) := ∫ z, TimeGroup.scale z ∂(r.dial B w U)

structure Metered (w) (U : (r.S B w).Cut) : Prop where
  reads : r.Reads B w U (r.dial B w U)
  mass : (r.dial B w U) Set.univ = ENNReal.ofReal (rk U)
  le : r.dial B w U ≤ r.dial B w ⊤
  integrable : Integrable TimeGroup.scale (r.dial B w U)

end Roster

structure Roster.Ready (r : Roster P L G ι) : Prop where
  valid : r.motion.Valid
  horizon : r.motion.Horizon
  phase (i) : (r.label i).Phase r.motion
  full (i) : (r.tape i).Full

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
