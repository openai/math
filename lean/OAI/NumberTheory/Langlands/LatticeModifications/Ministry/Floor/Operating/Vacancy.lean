module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vacancy
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VacantScale

/-!
# Extension of vacancy on the wheel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor.Operating
variable {Q : Floor r h e} (o : Q.Operating)
include o

theorem vacancy (d) {t : PIT.Station I} (u : t.U = r.U) (f : t.F = (wing r s d).F)
    (k : t.K = r.K) (c : t.s = r.s) :
    Peak.VacancyLift t r L := by
  intro Y g a _ z
  have pair := o.coupled d
  have zw : Vacant (wing r s d) L g := z.knobs u f k c
  refine Vacant.lift zw pair.split ?_ ?_ pair.opens (o.wingAboard (!d)).positive
  · have m := a.toAllowed
    rw [u, k, f] at m
    exact m
  · exact .of_forall fun i => (o.aboard.furnished i).toGood

end Floor.Operating
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
