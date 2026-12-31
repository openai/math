module

public import OAI.NumberTheory.Langlands.UnipQ
public import OAI.MeasureTheory.Langlands.PeriodicIntegration

/-!
# Adelic unipotent periods: interface

Compactness of rational quotient (as compact representatives), volume one,
and translation invariance.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

class HaveUnipotentDHaar : Prop where
  unipotent {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) :
    IsPeriod (s.unipotentRat F).range (s.unipotentDHaar F)

theorem Blocks.isPeriod_unipotent [HaveUnipotentDHaar F]
    {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) :
    IsPeriod (s.unipotentRat F).range (s.unipotentDHaar F) :=
  HaveUnipotentDHaar.unipotent s

end OAI.NumberTheory.Langlands
