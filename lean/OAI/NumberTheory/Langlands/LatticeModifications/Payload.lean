module

public import OAI.NumberTheory.Langlands.LatticeModifications.Posture

/-!
# Payloads

Entry creation given an arrow from chart auxiliary to shift ⊗ auxiliary
(payload). Orientation so that `read` of the entry acts by inserting the
payload next to the current grade.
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
variable (A) (f : Mor (F X) (F (V ⊗ₒ Y)))

def act (m : Mor (U ⊗ₒ V) W) : Mor (F (U ⊗ₒ X)) (F (W ⊗ₒ Y)) :=
  A.wl U f ≫ₐ F.map ((tAssoc _ _ _).inv ≫ₐ m ▷ₐ Y)

def wr (Z) : Mor (F (X ⊗ₒ Z)) (F (V ⊗ₒ (Y ⊗ₒ Z))) :=
  A.wr f Z ≫ₐ F.map (tAssoc _ _ _).hom

def wl (Z) : Mor (F (Z ⊗ₒ X)) (F (V ⊗ₒ (Z ⊗ₒ Y))) :=
  A.wl Z f ≫ₐ F.map ((tAssoc _ _ _).inv ≫ₐ
    (tBraid _ _).hom ▷ₐ Y ≫ₐ (tAssoc _ _ _).hom)

def via {X' Y'} (a : IsoA X' X) (b : IsoA Y' Y) : Mor (F X') (F (V ⊗ₒ Y')) :=
  F.map a.hom ≫ₐ f ≫ₐ F.map (V ◁ₐ b.inv)

def carry (v : Mor (F (tUnit N)) (F V)) (X) : Mor (F X) (F (V ⊗ₒ X)) :=
  F.map (tLUnit X).inv ≫ₐ A.wr v X

end Payload

namespace Posture

variable (a : Posture x g X) (b : Posture y k Y)

include a b in
omit [Tensor N] in
theorem gain (e : g + h = k) : h = y.g - x.g := by
  rw [← a.deg, ← b.deg, ← e, add_sub_cancel_left]

variable (R A) (f : Mor (F X) (F (R.v h ⊗ₒ Y)))

def writeCar : Car R A h x.aux y.aux :=
  Car.mk (F.map a.aux.inv ≫ₐ f ≫ₐ F.map
    ((R.v h ◁ₐ b.aux.hom) ≫ₐ (tBraid _ _).hom))

def write (e : g + h = k) : Ent R A x y :=
  (writeCar R A a b f).regrade (a.gain b e)

variable {R A}

/-- Entry is equipped with this payload. -/
def Writes (t : Ent R A x y) :=
  ∃ e, write R A a b f e = t

end Posture

end OAI.NumberTheory.Langlands.LatticeModifications
