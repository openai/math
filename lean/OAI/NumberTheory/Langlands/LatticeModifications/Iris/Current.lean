module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Instruments
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Economy

/-!
# Current economic standing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

structure Current (Q : Floor r h e) (allows : Province l → Prop) : Prop where
  paid : Q.Paid
  bonus : Q.Bonus
  gates : Gates r
  instruments : Instruments r.U h Q.W
  allowed : allows e.P
  honest : ∀ P, allows P → P.Honest
  cone : Cone r Q.D e Q.Z
  detector : Detector r Q.D e Q.Z allows

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
