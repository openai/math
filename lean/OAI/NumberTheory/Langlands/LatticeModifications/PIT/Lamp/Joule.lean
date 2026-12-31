module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scorch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Oxide
import OAI.NumberTheory.Langlands.DoorPay

/-! Book computation of the absolute flame cost in a gear. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

open ArithmeticShtukas Flue

namespace Lamp

variable {B : Bench} (p : Lamp B) (R : Graded B.N Grade)

abbrev display (f : p.eye.Fitted) : Socket B := ⟨p.H,p.eye,f⟩

abbrev joule (X Y Z : Tokens) (d : Coal (R.book.v Y))
    (H : p.Cut (R.book.v X)) (K : p.Cut (R.book.v Z)) :=
  Langlands.gap ((p.eval.map (Insert.one (R.book.mul X Y Z) d.ray)).push (p.wr H d.source))
    (p.wr K d.target)

lemma joule_spark (f : p.eye.Fitted) (r : p.eye.Rich) (X Y Z : Tokens)
    (e : deg X + deg Y = deg Z) (d : Coal (R.book.v Y))
    (H : p.Cut (R.book.v X)) (K : p.Cut (R.book.v Z)) :
    p.joule R X Y Z d H K = (p.display f).spark (R.mul e) d.ray H K := by
  have b : R.book.mul X Y Z = R.mul e := dite_eq_left e
  rw [joule, b, p.wr_eq_fitted f r, p.wr_eq_fitted f r]
  rfl

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
