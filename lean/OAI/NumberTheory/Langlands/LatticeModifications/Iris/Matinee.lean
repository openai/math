module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranties
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Showtime
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.TicketOffice

/-!
# Sufficient criterion on an approved plot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Mandate Worth Ministry Supply Custodian

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {I : Type} {M : Machine I} {r : Cab M P}
  {c : Census} {g : Sovereign} {q : Plot P}

private lemma exact_rat {s : Spire l} {a : Airspace s} (h : a.Valid) : s.Rational := by
  intro i
  obtain ⟨j,rfl⟩ := a.panel.surjective i
  refine ⟨(a.fan.b j : ℚ) / a.fan.W, ?_⟩
  rw [← h.panel_speed j]
  simp [Wall.Fan.speed]

lemma windy (h : P.Good) (a : q.Approved c g) :
    Wind q.e.toAirspace q.e.P (broadcast S c) :=
  broadcast_wind a.head.accepted h.pos_totalDim (exact_rat a.path.air) h.sane a.head.fits _

local notation "Q" => (r.floor q.e)
local notation "A" => (Allows c P)

variable [PrintingKit] [PeriodKit] [RecoveryKit]
  [Swan.Kit] [OpenWater]
  [Visibility]
  [Serre.Available.{0}]

theorem matinee
    [LengthComplete (Clerk.dial Q).D]
    (h : P.Good) (a : q.Approved c g)
    (instr : Instruments r.U r.h r.W)
    (vetted : (Q).Vetted A)
    (dry : Dry Q A)
    (st : (Q).Stable)
    (bank : Clerk.Bank Q P.feather.paint)
    (aura : Clerk.Aura Q P.feather.paint)
    (cone : Cone r.wheel r.D q.e r.Z)
    (detector : Detector r.wheel r.D q.e r.Z A)
    (rain : Rain Q) :
    Warranty (broadcast S c) r q.e := by
  have k : Current Q A := by
    refine ⟨vetted.paid,vetted.bonus,vetted.operating.gates,instr,⟨_,a.head,rfl⟩,
      fun P hP => ?_, cone, detector⟩
    obtain ⟨_,d⟩ := vetted.warehouses false P hP
    exact d.honest
  exact Showtime.warranty ⟨h,rfl,windy h a,k,rain,bank,aura,
    k.tickets vetted.operating st dry⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
