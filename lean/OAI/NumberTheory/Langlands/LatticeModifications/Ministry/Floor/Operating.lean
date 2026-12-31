module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Gates
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock

/-!
# Operating settings for the treasury
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor

/-- Exact normalization of the wheel scalar keys. -/
structure Scaled (Q : Floor r h e) : Prop where
  width : 1 ≤ Q.W
  exact_width (i) : (h i).width = Q.W
  zero (i) {t} : t ≤ 0 → ∀ X, ((h i).alpha t).app X = aid _
  add (i) {t u} : 0 ≤ t → 0 ≤ u → ∀ X,
    ((h i).alpha (t + u)).app X = ((h i).alpha t).app X ≫ₐ ((h i).alpha u).app X
  sleeve (i) : Sleeve (h i)

/-- Scale and stock settings, independent of peak mask geometry. -/
structure Operating (Q : Floor r h e) : Prop where
  basic : Q.Basic
  scaled : Q.Scaled
  slots : r.F.slots = s.slots
  covers : Q.D.Covers r.F
  gates : Gates r
  stock (Z) : Fissure.Stock r L Z
  coupled : Coupled s r h
  wingAboard (d : Bool) : Aboard (wing r s d) L

lemma Operating.aboard {Q : Floor r h e} (o : Q.Operating) : Aboard r L :=
  (o.stock ∅).aboard

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
