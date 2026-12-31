module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant

/-!
# Disbursing a grant
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Supply PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}

lemma Floor.Receives.grant [Serre.Available.{0}] {Q : Floor r h e} {paint offers allows}
    (pay : Q.Receives paint offers allows) (hue : Clerk.Hue Q paint)
    (pos : 0 < Worth.mass Ω Ω) : Clerk.Grant Q paint offers where
  bank := pay.bank
  hue := hue
  funded := pay.funded
  aboard := pay.vetted.operating.aboard
  pin := pay.pin
  trim := pay.vetted.operating.gates.trim
  starts := pay.vetted.operating.gates.starts
  ci := pay.ci
  pos := pos

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
