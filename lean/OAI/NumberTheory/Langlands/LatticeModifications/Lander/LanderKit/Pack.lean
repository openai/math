module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Winter

/-!
# Winter lifts a barrel supplier to all the packed licenses
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open Costume FieldSetup.Scope

class LanderKit : Prop where
  pack {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
    {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}
    {Pch : Legend.Patch l} {ω : FrostCode S.clock.totalDim} :
    x.Barrel H → 0 < S.clock.totalDim → Pch.Perennial →
    H.Winter Quake.InSeason Pch ω →
    x.Packed H Pch ω.suit

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
