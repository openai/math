module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil

/-!
# Record of an air transaction

The arithmetic oracle should work even at arbitrarily large assemblies
(the number of terms can vary with the year). Each receipt for splitting
is endorsed, and even with arbitrary Ready pages, *all* slot roots
are paid simultaneously. In this file we formulate the criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

open PIT
open scoped _root_.Topology

variable (v : Vigil x U y)

abbrev fog := air v.s₀ v.a.lamps

/-- Raw payment amount at a token (physical gap of its selected page,
normalized to the actual viewer wire). -/
def wages (d : v.Copy) (j : I) (b : Tokens) : ℝ :=
  let B := d (v.year j) b.pay
  let unit := ((v.k j).stamp b.pay).factor * v.dA b.pay j
  gap (v.low b.pay B j) (B j) / (v.W * v.dA b.pay j) * unit

/-- Roots in a swarm are actually paid with correct marker units. -/
def Covers (z : Qty) (t : Batch v.machine.N) : Prop :=
  ∀ m : Stamping t, Floats v.s₀ z m →
    ∀ r : Receipts v.machine t, Receipts.Valid U r →
      ∀ᶠ i in U.f, ∀ j,
        v.Seen i (r i j).root ∧ v.Numbered i (r i j).root.pay (m i j)

variable [Serre.Available.{0}]

abbrev Bill (t : Batch v.machine.N) :=
  Sb (airObj v.s₀ v.a.lamps t)

/-- Presentation of a layer and its price using these pages. -/
structure Presented (d : v.Copy) (t : Batch v.machine.N)
    (hi lo : v.Bill t) (price : ℝ)
    (r : Receipts v.machine t) : Prop where
  high : (v.raw d).airClaim v.s₀ r = hi
  low : (v.raw (v.lower d)).airClaim v.s₀ r = lo
  amount :
    Tendsto (fun i => ∑ j, v.wages d i (r i j).root *
      (v.machine.bench i).rank (Split.aux t i j))
      U.f (𝓝 price)

/-- Authentic layer at these width, batch and fee.
In particular, being raw air-claims means the layers are importable
through multiplication on receipt roots (`vouchers.imports`). -/
structure Recorded (z : Qty) (t : Batch v.machine.N) (fee : v.Fee)
    (hi lo : v.Bill t) (price : ℝ) : Prop where
  authorized : v.Authorized
  bounded : ∃ h, v.Bounded h fee
  vouchers : Split.Vouches v.s₀ v.a.lamps z t
  covers : v.Covers z t
  width : lo = (v.fog.depth _).push hi
  presented {h d} : v.Bounded h fee → v.Ready h fee d →
    ∀ r : Receipts v.machine t, Receipts.Valid U r →
      v.Presented d t hi lo price r

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
