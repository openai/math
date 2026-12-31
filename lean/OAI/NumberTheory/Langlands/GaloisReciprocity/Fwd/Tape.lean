module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.PMeter.Image

/-!
# Slot tapes with markers

See also `Scalar`.

One additional partial meter per **strictly fitting** slot. In addition to
the scalar aperture axiom we require an exact joint reading on each such
lens (cf. packet A-3, `packet-phases`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
variable {X : Type} [MeasurableSpace X] {σ : Measure X}

structure SlotTape (R : Arith) (L : ℝ) (X : Type) [MeasurableSpace X]
    extends SlotScalar R L where
  mark : Box L → PMeter base.Cut X

namespace SlotTape

variable (t : SlotTape R L X)

/-- Specialization to the p aperture at depth r. -/
def markAt (P : PrimePlaces R) (p : Nat.Primes) (r : ℝ) (B : Box L) :=
  (t.mark B).image (P.sp p 0 r t.base)

/-- Joint reading on a lens. -/
def lensPair (P : PrimePlaces R) (p : Nat.Primes) (r : ℝ) (B C : Box L) :=
  (t.markAt P p r B).pair (t.markAt P p r C)

/-- Lens with all conditions for relevance. -/
structure Reads (U : Set Nat.Primes) (p : Nat.Primes) (j : ℤ) (B C : Box L)
    (r : ℝ) : Prop extends Lens p j B C r where
  mem : p ∈ U
  src : B.mass < t.width
  tgt : C.mass < t.width

structure Valid (P : PrimePlaces R) (U : Set Nat.Primes) (σ : Measure X) : Prop
    extends t.toSlotScalar.Rich P U where
  prob : IsProbabilityMeasure σ
  carrier {B : Box L} : B.mass < t.width → (t.mark B).carrier = t.slot B
  law {B : Box L} : B.mass < t.width → (t.mark B).law = σ
  mark_mono {B C : Box L} : B ≤ C → C.mass < t.width → t.mark B ≤ t.mark C
  specializes {p} {B : Box L} {r : ℝ} : p ∈ U → B.mass < t.width → 0 < r →
    (t.mark B).Image (P.sp p 0 r t.base)
  fits {p j B C r} : t.Reads U p j B C r →
    (t.markAt P p r B).Fits (t.markAt P p r C)

structure Projects (t' : SlotTape R L X) (f : Mor t.base.gen t'.base.gen) : Prop
    extends t.toSlotScalar.Projects t'.toSlotScalar f where
  push_cell {B : Box L} : B.mass < t'.width →
    ∀ s, f.push ((t.mark B).cell s) = (t'.mark B).cell s

structure Optic (I : t.base.Cut) : Prop where
  split : t.Split I
  splits {B : Box L} : B.mass < t.width → (t.mark B).Splits (I ⊓ t.slot B)

end SlotTape

/-- A tower of slot tapes, one for each positive integer width.
Only existence of projections required. -/
structure SlotTower (P : PrimePlaces R) (U : Set Nat.Primes)
    (T : ℕ → SlotTape R L X) (σ : Measure X) : Prop where
  valid (n) : (T n).Valid P U σ
  width (n : ℕ) : (T n).width = n + 1
  mult (n) : (T n).mult = 1
  projects : ∀ {n m}, n < m → ∃ f, (T m).Projects (T n) f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
