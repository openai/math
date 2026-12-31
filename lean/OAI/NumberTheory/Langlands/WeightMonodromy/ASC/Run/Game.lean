module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Knobs
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Arena

/-!
# Run passive sensor ignition

Shared definitions for the proof of ASC.Forbid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open ArithmeticGeometry.Langlands

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type}

/-- Plate at ignition times, possibly empty. -/
structure High (k : Knobs) (b : Plate) : Prop where
  lo : k.T ≤ b.lo
  le : b.lo ≤ b.hi
  hi : b.hi ≤ k.T + 1/10
  age : b.a = k.a

structure Cell (k : Knobs) (b : Plate) : Prop extends High k b where
  width : b.hi - b.lo = k.ℓ

/-- Low-time sensor plate. -/
structure Low (k : Knobs) (b : Plate) : Prop where
  lo : -(1/10) ≤ b.lo
  le : b.lo ≤ b.hi
  hi : b.hi ≤ 1/10
  age : b.a = k.r
  width : b.hi - b.lo ≤ k.ℓ

/-- Lens orientation, left = high time. -/
def shot (p : Nat.Primes) : Shot := ⟨p, 1, .high⟩

def station (k : Knobs) (b : Plate) (p : Nat.Primes) : Plate :=
  ⟨b.lo - Real.log p.val, b.hi - Real.log p.val, k.r⟩

def Knobs.band (k : Knobs) : Finset Nat.Primes :=
  Pack.band (k.T - 1) (k.T + 1)

/-- Needed form of PNT. -/
def Rectangle (k : Knobs) (K : Sky) : Prop :=
  ∀ (b c : Plate), High k b → Low k c →
    let X := b.X K .high
    let Y := c.X K .low
    ∀ (bad : Finset Nat.Primes), Pack.mass bad ≤ k.J^(-0.9 : ℝ) →
      Y.mass * X.mass - k.rect ≤ ∑ p ∈ k.band \ bad, (shot p).area X Y

section

variable (k : Knobs) (F : Surface K S) (P : Palette S K.G I)

/-- Cell ignition score. -/
def fuel (b : Plate) : (F.slot (b.X K .high)).Flag P.core :=
  b.wind F .high k.ℓ P.x

/-- How we made the ignition drive. -/
inductive Fuse : (b : Plate) → (F.slot (b.X K .high)).Cut P.core → Prop
  | start {b} (high : High k b) (empty : b.hi = b.lo) : Fuse b ⊥
  | step {b c d D D'} (f : Fuse b D) (cHas : Cell k c) (high : High k d)
      (width : d.hi - d.lo = b.hi - b.lo + k.ℓ)
      (t : ℝ) (ext : Extend D ((fuel k F P c).ge t) D') : Fuse d D'

/-- Sensor: clipped y plus centered ramp. -/
def sensor (b : Plate) (s : Side) (i : I) : (F.slot (b.X K s)).Flag P.full :=
  b.wind F s k.r fun g => (trim k.r (P.y i g)).addConst (k.r / 2)

end

variable {F : Surface K S} {P : Palette S K.G I}

structure Ready [Fintype I] (k : Knobs) (E : Engine F P) (q : I → Nat.Primes) : Prop
    extends Tune k, Powered E k.C k.B k.τ where
  trial : Trial P q k.T k.ε k.B k.δ
  card : (Fintype.card I : ℝ) = k.J
  rectangle : Rectangle k K

/-- Cheap ignition. -/
structure Spark (k : Knobs) (E : Engine F P) (b : Plate)
    (D : (F.slot (b.X K .high)).Cut P.core) (L : Plate) : Prop where
  high : High k b
  fuse : Fuse k F P b D
  cell : Cell k L
  apart : b.hi ≤ L.lo
  cheap : E.budget D ≤ ↑k.budget
  signal : k.α/2 ≤ (E.react D (L.X K .high)).pair (L.display F .high P.x)
  mass : k.α/2 ≤ (b.X K .high).mass

/-- Receipt at station moved from L. -/
def Sent (k : Knobs) (E : Engine F P) (q : I → Nat.Primes)
    {A : Shape K} (D : (F.slot A).Cut P.core) (L : Plate) : Prop :=
  ∀ i,
    let b := station k L (q i);
    -k.loss ≤ (E.full D (b.X K .high)).pair (sensor k F P b .high i)

-- To prove:
-- (i) Ready → ∃ b D L, Spark
-- (ii) Ready → Spark → Sent
-- (iii) Ready → Spark → Sent → False (using Discharge.API)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
