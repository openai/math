module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles

/-!
# Concrete shuttles

Compatible with concrete local data. Use in closures with hypothesis
on mark laws in effect (`Threaded`, to be activated once).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications AG
open scoped AG.Concrete LatticeModifications.Concrete

class Threaded : Prop where
  mark (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : MarkActionLaws p k n E

end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open ArithmeticShtukas AG
open scoped AG.Concrete LatticeModifications.Concrete

abbrev shuttles [Threaded] : Shuttles where
  chain _ _ _ _ := inferInstance
  crossing _ _ _ _ := inferInstance
  tile _ _ _ _ := inferInstance
  mark := Threaded.mark

attribute [scoped instance] shuttles
attribute [scoped instance 100] Threaded.mark

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
