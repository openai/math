module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Slot.Cistern
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Mailbox

/-! # Full cistern interface (conditional until closure) -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open CategoryTheory.Langlands

open Lander
open scoped Ac

class CisternLaw : Prop where
  annual {E : Type} [Field E] [NumberField E]
    {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p}
    {K : Ac.{0}} [Tensor K] {N : Costumer K} {s : Script} {P : Plate l N s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    [LocalCore C] [SemTensor C] [TailTensor C]
    [Serre.Available.{0}] {border : Legend.Patch l} {H : Fleet R p} (o : x.Slot H) :
    x.Mailbox H border → ∀ M, (o.fountain M).Annual border

end OAI.NumberTheory.Langlands.LatticeModifications.Author
