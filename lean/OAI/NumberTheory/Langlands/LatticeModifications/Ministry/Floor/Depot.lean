module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bonus

/-!
# Warehouse for stencils

At each enlarged unary province, keep a booklet on year prices. The
raw pose prices bridge between all these booklets.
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
variable (Q : Floor r h e) (d : Bool) (P : Province l)

abbrev atProvince (u : Booklet h Q.b P.O.S) :
    Custodian.Period (wing r s d) h P.O :=
  { Q.unary d with booklet := u }

structure Depots (u : Booklet h Q.b P.O.S) : Prop where
  honest : P.Honest
  inside : P.inside s.q
  good : (Q.atProvince d P u).Good
  labels {A : Badges} : A.slots = {s.slot d} →
    ∀ V, Relabel (P.site s.q) ((Q.raw d).wallet V A) (u.wallet V A)

/-- Warehouse: a depot available in each permitted province. -/
def Warehouses (allows : Province l → Prop) : Prop :=
  ∀ d P, allows P → ∃ u, Q.Depots d P u

lemma Bonus.depots {Q : Floor r h e} (basic : Q.Basic) (b : Q.Bonus) (d : Bool) :
    Q.Depots d e.P (Q.uni d) :=
  ⟨basic.eagle.province,basic.eagle.inside,basic.good d,b.labels d⟩

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
