module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor

/-!
# The pricing wheel on a cab

This is syntax independent of any choices of annual frame, price
repricing, clearance layout or masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open PIT Supply Ministry

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Cab

variable {I : Type} {M : Machine I}
variable {P : Site l y} (r : Cab M P)

@[instance_reducible]
def wheel : PIT.Station I where
  U := r.U
  K := r.kit
  s := r.scale
  F := P.F
  batch := 5
  pad := 2
  trim := RoleSpare r.U
  starts _ := Tokens.Steps

/-- Floor of a pricing summit on this wheel. -/
@[instance_reducible]
def floor {Ω : Set (Offset S.n K)} (e : Eagle P.s Ω) :
    Floor r.wheel r.h e where
  D := r.D
  c := r.c
  lit := r.lit
  W := r.W
  b := r.b
  Z := r.Z
  uni := r.uni e.P
  raw := r.raw
  color d := (e.P.legend y (P.s.slot d)).paint P.t _

end Cab
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
