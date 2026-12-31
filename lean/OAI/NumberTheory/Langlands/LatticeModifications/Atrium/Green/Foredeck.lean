module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-!
# Beacon membership
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open ArithmeticIntersections Arith Point

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
variable {W : Atrium S} {I : Type}


theorem Atrium.Green.has [W.Physical] {o : Beacon W.bg I} {l : S.Scope o.p}
    (g : W.Green o l) (i : I) : (W.fleet o.p).has (o.vox i) := by
  cases g with
  | mk p e _ _ => exact (W.member p (e i)).has

example (W : Atrium S) (p) : (W.fleet p).gears S.chassis = W.bg.gears := rfl

end OAI.NumberTheory.Langlands.LatticeModifications
