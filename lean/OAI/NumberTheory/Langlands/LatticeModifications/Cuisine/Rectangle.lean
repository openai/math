module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-!
# Year-level sides and rectangle

Active coupons need not be cylinders in an actual tensor category on the viewer image.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT
open scoped Ac

variable {I : Type} {M : Machine I}

abbrev Sides (p : Lamps M) (a : Batch M.N) := ∀ i, (p i).Cut (M.wire i (a i))

def rect (p : Lamps M) (a b : Batch M.N) (X : Sides p a) (Y : Sides p b) :
    Sides p (a.mul b) :=
  fun i =>
    ((p i).eval.map (M.mult i (a i) (b i))).push (
      (p i).wr (X i) _ ⊔
      ((p i).eval.map (tBraid _ _).hom).push ((p i).wr (Y i) _))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
