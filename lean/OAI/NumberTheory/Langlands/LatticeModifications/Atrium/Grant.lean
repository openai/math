module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash

/-! Uniform sponsorship even before era admission. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Atrium
variable (W : Atrium S)

class Funded : Prop where
  sponsor (N) : ∃ D, ArchFlash.Sponsor S W.f.tuner W.active N D

theorem sponsor [W.Funded] (N) : ∃ D, ArchFlash.Sponsor S W.f.tuner W.active N D :=
  Funded.sponsor N

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
