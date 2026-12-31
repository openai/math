module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Barrel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil

/-!
# Barrel and packed tape API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open Costume

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}

namespace Tape

/-- Licenses furnished directly by a barrel supplier at each year. -/
structure Barrel (x : Tape P V.vox) (H : Fleet R p) : Prop extends x.Stock H where
  civil : P.win.Civil
  clear : P.win.Clear

/-- The full era licenses after packing by the economic and heating machinery. -/
structure Packed (x : Tape P V.vox) (H : Fleet R p) (Pch : Legend.Patch l)
    (dimmer : Finset ℕ → ℝ → ℝ) : Prop extends x.Barrel H where
  licenses : x.Licenses H Pch dimmer
  house : P.House (H.ore S)
  cafe : P.Cafe (H.ore S)

end Tape
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
