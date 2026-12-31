module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Actual endpoint: a fitted deposit gives a valid booth -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open ArithmeticShtukas.Tyrol PIT Emission Supply Wall

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {P : Counter S F} (D : Deposit (m.station U F) (x.wide p m) P)
    {b : x.Buttons} {j : ℕ → ℕ}

abbrev asBooth : Booth P where
  A := (x.stage U).bill F m
  desk := D.berth
  login := D.door

abbrev asStall : Stall P (x.venue U .direct F m) := D.asBooth.stall

lemma fee : D.asBooth.fee = D.passbook.issue .direct := rfl

variable {D}

lemma Fits.booth [DayLaw] [DepositLaw] (h : D.Fits b j) :
    D.asBooth.Valid (F.light j) := by
  obtain ⟨_,a⟩ := h.age
  exact ⟨a.polished,h.served.on_,h.served.paid,h.served.link⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
