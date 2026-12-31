module

public import OAI.NumberTheory.Langlands.LatticeModifications.Payload
import OAI.NumberTheory.Langlands.Streams
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Payload action calculation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {X Y Z : N} {g h k : G}
variable {x y z : Atom N G} {p q r : Pkt N G}

namespace Payload

variable {U V W : N}
variable (f : Mor (F X) (F (V ⊗ₒ Y))) (m : Mor (U ⊗ₒ V) W)

theorem act_wr (Z) :
    A.wr (act A f m) Z ≫ₐ F.map (tAssoc _ _ _).hom =
      F.map (tAssoc _ _ _).hom ≫ₐ act A (wr A f Z) m := by
  unfold act wr
  streams A [(tBraid _ _).hom] <;> strings

theorem act_via {X' Y'} (a : IsoA X' X) (b : IsoA Y' Y) :
    act A (via f a b) m =
      F.map (U ◁ₐ a.hom) ≫ₐ act A f m ≫ₐ F.map (W ◁ₐ b.inv) := by
  unfold act via
  streams A [aid _] <;> strings

theorem wl_via (Z) :
    via (wl A f Z) (tBraid _ _) (tBraid _ _) = wr A f Z := by
  unfold via wl wr
  streams A [aid _] <;> strings

variable (v : Mor (F (tUnit N)) (F V))

theorem wr_carry (X Y) :
    wr A (carry A v X) Y = carry A v (X ⊗ₒ Y) := by
  unfold wr carry
  streams A [aid _] <;> strings

theorem wl_carry (X Y) :
    wl A (carry A v Y) X = carry A v (X ⊗ₒ Y) := by
  unfold wl carry
  streams A [(tBraid _ _).hom] <;> strings

theorem via_carry (d : IsoA Y X) :
    via (carry A v X) d d = carry A v Y := by
  unfold via carry
  streams A [d.inv]
  · strings
  · conv => rhs; rw [← d.hom_inv]
    strings

theorem act_carry (X) :
    act A (carry A v X) m =
      A.wr (F.map (tRUnit _).inv ≫ₐ A.wl U v ≫ₐ F.map m) X := by
  unfold act carry
  streams A [(tBraid _ _).hom] <;> strings

end Payload

end OAI.NumberTheory.Langlands.LatticeModifications
