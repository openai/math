module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsProbe
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import Mathlib.Order.SupIndep

/-!
# Scalar slot tapes

Paper 8 forward phase construction, one width only. The scalar
tape of frequency slots used in the positive probe argument. Around age
`a` and log-band `I`, we expect a slot of mass `a * I.len` on a
neutral tape. Slots specialize through crossing lenses from adjacent
pitches. We isolate from the many axioms of the main tapes of Paper 1
just the properties we need; there is no dependence on those tapes here.

Validity only constrains slots that fit within tape width. A common
multiplicative factor in ranks is allowed (for tensoring a passive tape).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}

/-- `cost` is sufficient to pay for the cut (height is at most the given real number). -/
def Paid (A : R.Bundle) (X : A.Cut) (cost : ℝ) : Prop :=
  -A.d X ≤ cost

structure SlotScalar (R : Arith) (L : ℝ) where
  base : R.Bundle
  width : ℝ
  mult : ℝ
  slot : Box L → base.Cut

namespace SlotScalar

variable (t : SlotScalar R L)

/-- Properties of a tape relative to a set `U` of designated primes.
Also assume ambient and place axioms of `P` when using these. -/
structure Valid (P : PrimePlaces R) (U : Set Nat.Primes) : Prop where
  bw : 0 < L
  neutral : t.base.Neutral
  width_pos : 0 < t.width
  mult_pos : 0 < t.mult
  rank : t.base.rank = t.mult * t.width
  mono {B C : Box L} : B ≤ C → C.mass ≤ t.width → t.slot B ≤ t.slot C
  slot_rank {B : Box L} : B.mass ≤ t.width →
    R.rank (t.slot B).obj = t.mult * B.mass
  indep : ∀ {s}, Family t.width s → s.SupIndep t.slot
  lens {p : Nat.Primes} {j : ℤ} {B C : Box L} {r : ℝ} : p ∈ U → |j| = 1 →
    B.mass ≤ t.width → C.mass ≤ t.width → Lens p j B C r →
    P.sp p 0 r t.base (t.slot B) ≤ P.sp p 0 r t.base (t.slot C)

/-- Extra scalar condition used for specializing optics: a basis partner at each
good p with which the slot always reduces independently. Stated concretely to
ease passage to limits. -/
structure Rich (P : PrimePlaces R) (U : Set Nat.Primes) : Prop extends t.Valid P U where
  short : L < Real.log 2
  local_pair {p : Nat.Primes} {B C : Box L} {r : ℝ} :
    p ∈ U → Partners t.width B C → Off p B.band C.band → 0 < r →
      Disjoint (P.sp p 0 r t.base (t.slot B)) (P.sp p 0 r t.base (t.slot C))

/-- Compatibility with a narrower tape by an integral quotient.
Only generic compatibility on slots is required. -/
structure Projects (t' : SlotScalar R L) (f : Mor t.base.gen t'.base.gen) : Prop where
  width_le : t'.width ≤ t.width
  mult_eq : t'.mult = t.mult
  integral : t.base.Integral t'.base f
  push {B : Box L} : B.mass ≤ t'.width → f.push (t.slot B) = t'.slot B

/-- Split by all pairs of complementary slots (a scalar optic). -/
def Split (I : t.base.Cut) : Prop :=
  ∀ ⦃B C⦄, Partners t.width B C → (I ⊓ t.slot B) ⊔ (I ⊓ t.slot C) = I

end SlotScalar
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
