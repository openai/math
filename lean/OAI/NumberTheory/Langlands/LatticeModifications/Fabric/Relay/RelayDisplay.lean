module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Relay.RelayLatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch.LatchWire
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Latch.LatchRight
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Display

/-!
# Display of the ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac

variable {K C : Ac.{0}} [Tensor K] [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {F : TFun K C} {A : Armor} {G : TFun K A.B.N} {X Y Z : K}

namespace Relay

variable (r : Relay F A G)

/-- Extend the observation to arrows of the category. -/
def see (v : A.View) : SpMap r.lock.ink.toRawPP
    ((A.port v).pull r.lock.right).sys.toRawPP where
  sp {X} p := (r.view v).sp (X := X) p
  sp_bot {X} := (r.view v).sp_bot (X := X)
  sp_top {X} := (r.view v).sp_top (X := X)
  inc f _ _ h := (r.lock.sent f v).inc h

def display : Display r.lock.ink A where
  via := r.lock.right
  look := r.see
  size v {X} p := (r.view v).rk_sp (X := X) p

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
