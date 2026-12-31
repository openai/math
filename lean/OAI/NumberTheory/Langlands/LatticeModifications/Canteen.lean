module

public import OAI.NumberTheory.Langlands.LatticeModifications.ATRPost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Weathered
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.TariffCard.Height
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Contract.Bid
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bid.Erosion
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Homes
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smolder
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

/-!
# Smeltery service

Uniform gate heating at positive-width apertures. At each required
height of the satellite, the output coupon works for the whole
family of home tests.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lander Author Sweep Iris Probe Clearance
open ArithmeticShtukas Latitude Mountain
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Tape P V}
    [Serre.Available.{0}]

namespace Persona
variable {I : Type} {U : UFrame I} {b : Album x U} {y : ℕ → S.QuakeShape}
    (a : Persona b y) (o : Thermo a.twin)
    (h : Cache.Perch b.run.years U a.twin.fx a.twin.fy a.m)

def Stocks (τ : Mountain.Task (Worth.Mask S)) : Prop :=
  ∀ u, o.Satellite h τ u →
    let t := o.trolley h (a.grant τ) τ u
    Nonempty (t.Voucher t.hull) ∧ t.Realizes t.rack

structure Smelt [MintLaw] [PricingAPI] (bid : Bid) : Prop where
  hot : HotRack (X := o.dialX h) (a.homes o h)
  fires (τ : Mountain.Task (Worth.Mask S)) :
    τ.Priced S → τ.label = 0 → a.Stocks o h τ →
    ∀ δ ∈ Set.Ioc (0:ℝ) 1, Hill.Narrow δ τ.mask →
    ∀ v : ℚ, o.High τ v → bid.k * τ.a ≤ v →
      ∃ f ∈ (o.gift h (a.grant τ) τ).T v,
        Smolders (X := o.dialX h) o.d (fun s => o.card.height s)
          (a.homes o h) (f.cash τ.mask) (a.grant τ).rate (bid.erosion o.d δ)

end Persona

def Lander.Tape.Smeltery [MintLaw] [PricingAPI] (x : Tape P V)
    (H : Fleet R p) (d : Dealer S) : Prop :=
  ∀ {I : Type} {U : UFrame I} {b : Album x U} {y} (a : Persona b y)
    {o : Thermo a.twin} {D : Domain S.clock} {bid},
    b.H = H → a.Weathered D o → Contract d p D bid →
    ∀ h : Cache.Perch b.run.years U a.twin.fx a.twin.fy a.m,
      h.Valid U → a.Smelt o h bid

end OAI.NumberTheory.Langlands.LatticeModifications
