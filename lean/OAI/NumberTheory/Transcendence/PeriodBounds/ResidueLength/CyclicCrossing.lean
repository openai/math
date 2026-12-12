module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Cyclic crossing — the two paths for finite temperatures

*Arithmetic estimates* F4; *p-adic Schanuel* cyclic crossing. For every furnace with template laws.
See PeriodBounds.ResidueLength.CyclicPaths about label conventions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

class Claims : Prop extends OperatorBounds where
  paths [OperatorBounds] {ι : Type} (C : PriceSystem ι) (e : FlagTests.FlagTemplateLaws C) :
    Paths (W := CoreState (Hall C)) (fun X a b => ⟨_, e.balanced_ghz X a b⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
