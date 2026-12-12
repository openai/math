module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices

/-! Abbreviations for some frequent page wiring gates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable (F : ThermalInput) (n : ℕ)

abbrev zipG (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    F.page n X ◇ F.page n Y ⇝ F.page n (X × Y) :=
  AdmissibleGate.perm (rowZip _ X Y)

abbrev mapG {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    F.page n X ⇝ F.page n Y :=
  AdmissibleGate.perm (rowMap _ e)

abbrev nextG (X : Type) [Finite X] [Nonempty X] :
    F.page n X ◇ F.page n X ⇝ F.page (n + 1) X :=
  AdmissibleGate.perm (pageNext _ n X)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
