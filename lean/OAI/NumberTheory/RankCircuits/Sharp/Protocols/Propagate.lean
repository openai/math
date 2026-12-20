module

public import OAI.NumberTheory.RankCircuits.Sharp.Flowering
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Spin
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

open Analytic NumberField

/-- Propagation from gate engines to the sharp packet estimates and analytic
elimination conclusion. Constants uniform in ambient field. -/
theorem propagate [Spectrum.WAPI] : Propagate := by
  obtain ⟨K,_,_,_,sqrt,lift⟩ := common_field
  have : IsTotallyComplex K := tc_of_i sqrt
  intro C h
  have pc := Studio.cutRate_pos C h
  let k := paint (Studio.cutRate C h) + 1
  have pk : 1 ≤ k := by unfold k paint; cash only [pc]
  refine ⟨k + 8 * lint K + k * lint K ^ 6, by lcash -zeta only [pk],?_⟩
  intro F _ _ _ i S P law harvest gauss destruction engines
  have : IsTotallyComplex F := tc_of_i i
  obtain ⟨ι⟩ := lift i
  have s : Studio P ι C := ⟨h,engines ι⟩
  have f (j : F →+* F) : Studio P j C := ⟨h,engines j⟩
  exact ⟨Payload.packets pk le_rfl (s.cut.payload pc le_rfl)
      (fun j => (f j).cut.payload pc le_rfl), s.calibrate.2⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
