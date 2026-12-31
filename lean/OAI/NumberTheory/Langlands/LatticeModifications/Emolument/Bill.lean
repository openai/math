module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Weight
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Curfew
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-!
# Paid provenance at a shutter

Uses the premiums, office leases and readings of *this* shutter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open _root_.Filter

open Author

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

open PIT

variable [Serre.Available.{0}]

variable (z : a.Photo) (X : z.B.A.Rig)

abbrev berth := (z.till X).deposit.berth
abbrev play := (berth z X).B

variable [LocalCore C] [SemTensor C] [TailTensor C]

structure Billed (patch : Legend.Patch l) (z : a.Photo) (X) : Prop where
  hired : Hired patch z X
  balance : Balance z X
  shop : Shop (berth z X) (post z X) S.clock.totalDim
  curfew : Curfew (w := b.run.years.wharf a.m U z.g) (z.till X).deposit

namespace Billed

open scoped _root_.Topology

variable {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}
  (B : Billed patch z X) {u : (play z X).seeds.Obj}
  {t : (play z X).test.Packet} (live : (play z X).roll.live u t)

include B live

/-- Live stub. -/
theorem reads :
    let q := plate (play z X) u t
    let price := len _ ((play z X).roll.obj u t)
    Exposure (play z X) u t ∧
      (post z X).Rules (watch z).s₀ q ∧
      (watch z).Recorded q.tag.width q.box (yFee z X q.tag.yaw)
        (room z X q false) (room z X q true) price :=
  let e := B.shop.compensated.exposure live
  ⟨e, B.balance _ e.valuable⟩

/-- Earnings formula.

For **any** good mint of unit multiplier.
Any pages that tell the live premium.
Any receipts (even without tearing).
Take measured salary at the physical page roots,
in the normalizations and weights `Vigil.amount`.
This computes the packet charge — equivalently (`Candor.packet`),
its rank times Euler evaluation at packet label.
For total weight see `Exposure.mass`.
For receipt existence and ready-to-pay supply see
`Recorded.vouchers`, `Recorded.bounded`, `Authorized.exists_ready`.

This is the ordinary (no script differential) calculation;
for differential measurements (on any articles) see `Audited`.
-/
theorem paid {Y : Mint (play z X).studio.heart} (y : Y.Good 1) :
    let q := plate (play z X) u t
    let fee := yFee z X q.tag.yaw
    ∀ ⦃h⦄, (watch z).Bounded h fee →
    ∀ ⦃d⦄, (watch z).Ready h fee d →
    ∀ r, Receipts.Valid U r →
      Tendsto (fun i => (Vigil.amount (tags (play z X) q) d r i : ℂ)) U.f
        (𝓝 (packetCharge (play z X).studio Y u t)) := by
  intro q fee h b d ready r valid
  obtain ⟨e,_,rec_⟩ := B.reads live
  rw [(B.shop.candor y).paid live]
  exact (rec_.amount b ready e.floats valid).ofReal

end Billed
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
