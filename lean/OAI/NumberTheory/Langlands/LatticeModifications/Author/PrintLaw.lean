module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link

/-! # Wage interface (conditional until closure) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author
open Lander
open scoped Ac

class PrintLaw : Prop where
  ink {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    [Serre.Available.{0}]
    {b : Album x U} {border : Legend.Patch l} :
    b.Folio border → b.Ink border

end OAI.NumberTheory.Langlands.LatticeModifications.Author
