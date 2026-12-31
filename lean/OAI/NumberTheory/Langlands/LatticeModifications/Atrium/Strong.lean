module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-! The Atrium predicate for era laws includes a large-prime requirement. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}]

variable [Wires.ExtensionKit.{0, 0}]

namespace Atrium

variable (W : Atrium S)

/-- Any scope on an actual outpost at a strong prime. -/
def good (o : Outpost W.bg) (_l : S.Scope o.p) : Prop := S.Strong o.p ∧ W.active o

theorem good_o (p : Nat.Primes) (e : (W.B.prime p).Eval) (h : S.Strong p) (l : S.Scope p) :
    W.good (W.o p e) l :=
  ⟨h, active.mk p e⟩

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
