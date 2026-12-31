module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Krill

/-!
# Filtering at an actual deposit
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Emission Supply Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
      {b : x.Buttons} {j : ℕ → ℕ}

variable [KrillLaw]

lemma Fits.filteredBy (v : D.Fits b j) :
    ∀ᶠ i in U.f, (p i).FilteredBy ((x.viewer m).lamp i) :=
  let ⟨_,h⟩ := v.shade
  h.mono fun _ g => KrillLaw.shade g

variable [Serre.Available.{0}] [DepositLaw]

/-- Matrix germ annihilation at the paid passage. For the resulting
reader-level formula use `Passage.Filters.kill`. -/
lemma Fits.filters (v : D.Fits b j) :
    (D.office.lease (m.station U F)).Filters (m.station U F)
      P.ledger.heading (x.viewer m).lamp :=
  let s := v.served.sent
  KrillLaw.office D.office D.paint.bill.edict _ le_rfl s.fluent.heading rfl
    s.laws v.filteredBy

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
