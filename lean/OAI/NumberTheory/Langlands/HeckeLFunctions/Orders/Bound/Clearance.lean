module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Law
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracDense

/-!
# Clearing orders

Bounded-below deleted coordinate times complementary ideal member
is ordinary on each basic sub-open of the deletion open.
-/

@[expose] public section

open PrimeSpectrum OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D : Display k} [IsSite D]
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {L : Orders D P} [L.Law] {s : L.S} {X : D.Test} {p q : P} {x y : L.O s X}

lemma Bound.clearance (hx : L.Bound s p X x)
    (hy : Reg.val y ∈ (L.ideal s (-p)).on X)
    {b : X.base.unop} (hb : basicOpen b ≤ (L.patch s).on X) :
    ∃ a : X.base.unop, Reg.resO hb (x * y) = Reg.inc _ a := by
  have hz := hx.mul_mem hx.fit.neg hy
  rw [add_neg_cancel] at hz
  obtain ⟨a,ha⟩ := Frac.exists_res_of_one (Law.ordinary s X hz) hb
  exact ⟨a, ha.symm⟩

lemma Bound.clear_gate (hx : L.Bound s p X x)
    {b : X.base.unop} (hb : L.Gate s q X b) {m : ℕ} (hm : 0 < m)
    (hp : -p ≤ m • q) :
    ∃ a : X.base.unop, Reg.resO hb.small (x * L.inc s X b ^ m) = Reg.inc _ a := by
  apply hx.clearance
  apply Law.ideal_anti hx.fit.neg (hb.fit.nsmul m) hp X
  rw [map_pow]
  exact hb.fit.pow_mem hb.mem hm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
