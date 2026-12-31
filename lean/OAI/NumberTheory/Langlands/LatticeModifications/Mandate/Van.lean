module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Era form of a calendar cab

When extracting `Cab` from literal era years with a theme and a wide lamp,
one wants to remember definitionally the connections to the records,
machine and viewers. `Van` is just the stripped-down constructor for that
use case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open PIT Supply Custodian Emission

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I} {x : Years C T}

/-- Constructor for a cab at records in a theme. -/
structure Van (U : UFrame I) (m : T.Records) (wide : (i : I) → Lamp (x i).bench)
    (P : Site l y) where
  D : Deck U
  c : I → Vacuum.RateCard
  W : ℝ
  h : Holders (M := x.machine m) wide
  lit (i) : (wide i).Lit
  sun : ℝ → Sun (x.machine m)
  b : Books h.gears
  uni (R : Province l) : Bool → Booklet h b R.O.S
  raw : Bool → Booklet h b P.s.q.Pair
  Z : Booklet h b (P.s.q.Pair × P.s.q.Pair)

@[instance_reducible]
def Van.cab {U m wide} {P : Site l y} (v : Van (x := x) U m wide P) :
    Cab (x.machine m) P :=
  { v with
    U := U
    kit := m.kit
    scale := m.scale
    bare := x.viewer m
    paid := ⟨wide, fun _ => ()⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
