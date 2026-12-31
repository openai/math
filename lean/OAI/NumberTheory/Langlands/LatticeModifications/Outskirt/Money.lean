module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-!
# Coupons for insertion

One concrete choice of insertion currency. The choice uses only the
seat-side data; it doesn't need the donor, nor even a face. It's a
`Mint` coin for a plain word in inventory in the good setting
(costumer On, costume Ready, record Sound; see `Cash`):
use the *ambient* rotor to feed the bill (split epi on plain words),
then cash via isos to or from the unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open Supply PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable (x : Costume E S) {X : K} {Y : x.B.N}

def trim (b : Mor (x.wire X) Y) : Mor (x.wire X) (Y ⊗ₒ tUnit _) :=
  b ≫ₐ (tRUnit _).inv

abbrev beam (X : K) := (E.src X).map x.wire.toSTFun

def feed (b : Mor (x.wire X) Y) :=
  Insert.through (trim x b) (beam x X).val

def money (a : S.Record) (D : Tokens) : Coin x.B ((x.gear a).v (deg D)) :=
  Classical.epsilon fun g => Exposes g (feed x (x.bill a D))

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
