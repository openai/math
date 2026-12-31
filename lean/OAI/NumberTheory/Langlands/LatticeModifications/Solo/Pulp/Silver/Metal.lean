module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Silver

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply Filter Solo

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {R : Type}

open Filigree Wall Moray

variable [Serre.Available.{0}]

/-- Silver does not even mention the surrounding face.
Thus the Traveler may see the solvency of a narrow payload earned
on a narrow Trip, at an appointment on a broader face. -/
theorem Silver.changeFace {p : Pulp W} {D : Daylight S} {r : Reservoir} {c : Census}
    {g : Rise p.l Unit} {P : Pantry g} {K : Set S.clock.Color}
    {f : Face} {j : ℕ} {v : S.FanMap}
    {M : Type} {A : Coffer g M} {s : Silverware p.seat M}
    (ok : p.Silver D r c P K f j v A s) (h : Face) :
    ({ p with face := h } : Pulp W).Silver D r c P K f j v A s :=
  ⟨ok.countable, ok.cut, ok.made, ok.punch, ok.endowed, ok.wax⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
