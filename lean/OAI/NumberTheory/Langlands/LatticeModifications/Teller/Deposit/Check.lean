module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-! # Receipt for a Teller deposit -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Supply Emission Wall _root_.CategoryTheory

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} (D : Deposit (m.station U F) (x.wide p m) P)

/-- Deferred till. -/
abbrev drawer (f : D.berth.feasible) :=
  (D.berth.till f).home.defer (Lab.orthant F) P.dir.old

/-- Direct receipt via the logbook, to align targets literally. -/
abbrev Check (f : D.berth.feasible) (θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C) :=
  (x.scene U F m).Ticket .direct (D.berth.till f).home P.dir.old
    (D.berth.seed.pre D.door) 1 θ

variable {D}

theorem Sends.has_check {t} (h : D.Sends t) : ∃ θ, D.Check h.feasible θ := by
  have d := h.sold .direct
  rw [h.passbook] at d
  exact d

theorem Fits.has_check [AngleLaw] {b : x.Buttons} {j} (h : D.Fits b j) :
    ∃ θ, D.Check h.sends.feasible θ :=
  h.sends.has_check

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
