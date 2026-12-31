module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Kit

/-!
# Moon: case-independent ingredients

A short list for the case-independent data required by the bookkeeper,
besides links, numerical guarantee and positive award.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny
set_option autoImplicit false

open Supply PIT Peak Wall

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}

structure Moon (p : Duo x y v) (D : Duplex U x.P.Yaw)
    (P : v.Envelope U) (q : Award x y) : Prop where
  space : Space x y v
  awards : Awards x D P
  fuel : Fuel p D P (rate q)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
