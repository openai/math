module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.ForwardDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Probe capacity in arithmetic

Data definitions. Main payment results in `DeltaAPI.lean`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {R : Arith} {L : ℝ}

namespace Probe

variable (q : Probe L)

/-- Probe payment schedule for a neutral bundle. -/
def schedule (A : R.Bundle) : Delta.Schedule Index A.Cut where
  tariff i := {
    adm := A.Rational
    price := fun v => rk v - (A.d v).toReal / q.beta i
  }
  ultra := q.ultra
  mass := fun i => (q.high i).mass

/-- Affordable in height-discount units up to relative error. -/
def Affordable (A : R.Bundle) (x : Index → A.Cut) (b : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in q.flt, ∃ y, dist (x i) y ≤ ε * (q.high i).mass ∧
    Paid A y ((b + ε) * q.beta i)

/-- Limiting density of a test, in total units (not dividing by the
slot multiplier). -/
def density {M : Type*} [Lattice M] [Ranked M] (x : Index → M) : ℝ :=
  limUnder q.flt (fun i => rk (x i) / (q.high i).mass)


/-- Intersection length summed over a probe sample. Uses degree: places
have weight one. -/
def overlap (P : PrimePlaces R) (U : Set Nat.Primes) (A : R.Bundle) (B : Box L)
    (i : Index) (v w : A.Cut) : ℝ :=
  q.total U B i fun p =>
    R.deg (P.sp p 0 (q.depth B i p) A v ⊓ P.sp p 0 (q.depth B i p) A w).obj

end Probe

namespace SlotScalar

variable (t : SlotScalar R L) (q : Probe L)

def highSlot (i : Probe.Index) : t.base.Cut :=
  t.slot (q.high i)

/-- A probe test. -/
def Test (x : Probe.Index → t.base.Cut) : Prop :=
  ∀ᶠ i in q.flt, x i ≤ t.highSlot q i

/-- A test with efficient approximations. -/
structure Efficient (x : Probe.Index → t.base.Cut) : Prop where
  test : t.Test q x
  affordable : q.Affordable t.base x (t.width * q.density x)

/-- Affordability assumption on the scalar high slot. -/
def ProbeCheap : Prop :=
  q.Affordable t.base (t.highSlot q) (t.width * t.mult)

end SlotScalar
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
