module

public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Knot
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! # Multiplication × matrix cell evaluation

`knot` comes from Car pairing: composing with this map after
tensoring cells produces the coefficient of their whisker-and-compose
product in either order. Thus naturality against the cell action
follows by associativity.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R : Graded N G} {F : AF N C} {A : Active F}
variable {x y : Atom N G}

private lemma Graded.knot_collect (R : Graded N G) (x y : Atom N G) :
    R.knot x y = Car.collect R x.aux y.aux (rfl : x.g + y.g = _) := by
  unfold knot tInterchange Car.collect
  simp only [IsoA.trans, Mor.seq_assoc]
  rfl

lemma Ent.knot_wl (z : Atom N G) (f : Ent R A x y) :
    A.wl (z.val R) f.eval ≫ₐ F.map (R.knot z y) =
      F.map (R.knot z x) ≫ₐ (f.wl z).eval := by
  let u : Car R A z.g (z.val R) z.aux := Car.mk (aid _)
  let v : Car R A x.g (x.val R) x.aux := Car.mk (aid _)
  have a := Car.thenTo_assoc (u.whiskR _) (v.whiskL _) (f.whiskL _) rfl
    (by rw [add_assoc, add_sub_cancel]) (add_sub_cancel ..) rfl
  have b := congrArg Car.arr a
  rw [← Car.whiskL_thenTo, Car.pair, Car.arr_thenTo, Car.pair,
    Car.arr_thenTo] at b
  simp only [u, v, Car.arr_mk, Active.wr_aid, Active.wl_aid, Mor.aid_seq] at b
  rw [R.knot_collect, R.knot_collect]
  unfold eval wl
  rw [Car.act_regrade]
  exact b.symm

lemma Ent.knot_wr (f : Ent R A x y) (z : Atom N G) :
    A.wr f.eval (z.val R) ≫ₐ F.map (R.knot y z) =
      F.map (R.knot x z) ≫ₐ (f.wr z).eval := by
  let u : Car R A z.g (z.val R) z.aux := Car.mk (aid _)
  let v : Car R A x.g (x.val R) x.aux := Car.mk (aid _)
  have a := Car.thenTo_assoc (u.whiskL _) (v.whiskR _) (f.whiskR _) (add_comm ..)
    (by rw [add_comm x.g, add_assoc, add_sub_cancel, add_comm])
    (add_sub_cancel ..) (add_comm ..)
  have b := congrArg Car.arr a
  rw [← Car.whiskR_thenTo, Car.pair' _ _ rfl, Car.arr_thenTo, Car.pair' _ _ rfl,
    Car.arr_thenTo] at b
  simp only [u, v, Car.arr_mk, Active.wr_aid, Active.wl_aid, Mor.aid_seq] at b
  rw [R.knot_collect, R.knot_collect]
  unfold eval wr
  rw [Car.act_regrade]
  exact b.symm

end OAI.NumberTheory.Langlands.LatticeModifications
