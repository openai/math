module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Transmission
public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Console
public import OAI.NumberTheory.RankCircuits.Sharp.Flowering

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder

/-- Gates from payload/layouts and local API. -/
theorem gates [PrismAPI] (layers : Local) (digits : DigitSupply)
    (layouts : Layouts) : GateStep := by
  have games : ConsoleSupply := by
    intro F _ _ S T P _ K _ _ _
    exact Console.supply K T P
  obtain ⟨C,hC,h⟩ := transmission layers digits layouts games
  exact ⟨C,hC,fun F _ _ _ => h F⟩

end OAI.NumberTheory.RankCircuits.Sharp
