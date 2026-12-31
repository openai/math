module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Retune
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Wheel tuning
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

lemma ci : r.U.CI :=
  let ⟨_,g,_⟩ := o.aboard.stock.has_heading
  ⟨_,g⟩

lemma nonempty : r.F.Nonempty :=
  (wing_nonempty o.slots false).mono (r.F.onSlots_subset _)

lemma retune : r.Retune where
  tuned := (o.basic.printing.kit.and (o.basic.printing.valid.tuned o.covers)).mono
    fun _ k => k.1.symm ▸ k.2
  inflating := o.aboard.stock.inflating
  nonempty := o.nonempty
  trim A B := by
    rw [o.gates.trim]
    exact fun a h => a.via_addr (h.mono fun _ hi t m =>
      let ⟨_,n,e⟩ := hi t m
      ⟨_,n,e.symm⟩)

end Floor.Operating
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
