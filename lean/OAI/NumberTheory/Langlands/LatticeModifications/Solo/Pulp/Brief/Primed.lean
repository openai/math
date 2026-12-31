module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate

/-! # Unary slots WT-ready -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp

open ArithmeticIntersections Arith Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]
  {W : Palace S}

variable {P : Pulp W} {g : Rise P.l Unit}
  {z : g.Tags} {G : Face} {j : ℕ} {d : Diadem g} {k : Crown d} {c : Census}

lemma Brief.ready (h : P.Brief z G j k c) : d.A.WTReady :=
  ⟨inferInstanceAs (Subsingleton Unit), k.epoch.body, h.cut.usable.portrait⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp
