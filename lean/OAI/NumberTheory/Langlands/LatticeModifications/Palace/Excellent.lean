module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Prepared
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rote
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.Origin
public import OAI.NumberTheory.Langlands.Transverse.Balance

/-! # An excellent palace

The full arithmetic installation satisfying all the basic laws. This is
the output criterion of `../Spine`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Palace
variable (W : Palace S)

class Excellent : Prop where
  valid : W.B.Valid
  prepared : W.Prepared
  practiced : W.Practiced
  clean : W.Clean
  mass (p e) : (W.o p e).sys.mass = len W.B.R.N
  strong : Transverse.Strong (len W.B.R.N)
  headliner : letI := valid; W.f.Headliner
  home : W.Homeward

attribute [instance] Excellent.valid Excellent.prepared Excellent.practiced Excellent.clean

theorem headliner [W.Excellent] : W.f.Headliner :=
  Excellent.headliner (W := W)

theorem strongMass [W.Excellent] (p e) : Transverse.Strong (W.o p e).sys.mass := by
  rw [Excellent.mass]
  exact Excellent.strong (W := W)

def root [W.Excellent] (p e) : W.origin p e :=
  (Excellent.home (W := W) p e).some

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
