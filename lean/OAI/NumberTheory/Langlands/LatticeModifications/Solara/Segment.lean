module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain

/-!
# Segment request

For interpreting exchange on supported classes, toward §101
and the end of the introduction. Work segment by segment in
an appointment: fix the center, but allow the request and fan to vary.

* `Segment`: one request (bare or marked) on one fan.
* `Token`: the salon data instantiated at that request.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

set_option autoImplicit false
open Filigree Wall Supply Moray

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

structure Segment (Q : (g.shape g.base).Center) where
  request : Locker.Request Q
  v : S.FanMap

variable {Q : (g.shape g.base).Center}

structure Token (s : Segment Q) where
  pkg : s.request.Package
  Y : Set (Root g)

abbrev Token.salon {s : Segment Q} (t : Token s) : Salon g :=
  s.request.salon t.pkg t.Y

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
