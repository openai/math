module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Applicant
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Wheel gates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

/-- Wheel settings. This file does not govern the batch value. -/
structure Gates (r : PIT.Station I) : Prop where
  pad : 1 < r.pad
  starts : r.starts = fun _ => Tokens.Steps
  trim : r.trim = RoleSpare r.U

namespace Gates

lemma slack (g : Gates r) : Slack r where
  pad := g.pad
  trim _ := by rw [g.trim]; exact id

lemma slotted (g : Gates r) : r.Slotted where
  pad := by linarith [g.pad]
  trim := by
    rw [g.trim]
    exact fun h l => h.mono (.of_forall l)
  steps y := by
    have := y.terms
    rw [g.starts] at this
    exact this.mono fun _ h => h.2

lemma adjusted (g : Gates r) (stock : WellStocked r.U r.K r.F) : r.Adjusted where
  stock := stock
  pad := g.slotted.pad
  trim := g.slack.trim
  refills := Station.refills_steps stock
    (by rw [g.starts]; exact .of_forall fun _ _ => id) g.slack.trim

lemma wing_gates (g : Gates r) (d) : Gates (wing r s d) :=
  ⟨g.pad,g.starts,g.trim⟩

end Gates

lemma wing_slots (slots : r.F.slots = s.slots) (d) :
    (wing r s d).F.slots = {s.slot d} := by
  change (r.F.onSlots _).slots = _
  rw [Face.slots_onSlots,slots]
  exact Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr (s.slot_mem _))


lemma wing_nonempty (slots : r.F.slots = s.slots) (d) :
    (wing r s d).F.Nonempty :=
  Finset.image_nonempty.mp (show (wing r s d).F.slots.Nonempty from by
    rw [wing_slots slots]; exact Finset.singleton_nonempty _)

lemma bisects (diff : s.x ≠ s.y) (slots : r.F.slots = s.slots) (d) :
    Bisects r {s.slot d} {s.slot (!d)} := by
  have left : Bisects r {s.x} {s.y} := ⟨Finset.disjoint_singleton_left.mpr
    (fun h => diff (Finset.mem_singleton.mp h)), by rw [slots,Finset.singleton_union]; exact le_rfl⟩
  cases d
  · exact left
  · exact left.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
