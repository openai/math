module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Escort

/-!
# Escort: vacancy and Legacy condition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Filter


variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}

/-- Extension of vacancy to joint slot. -/
def VacancyLift (s t : Station I) (L : Lamps B) :=
  ∀ (Y : I → Tokens) (g : Coins B Y),
    Usage s.U s.K s.F (openLane I) Y →
    Approaches s.U s.F (fun i => (Y i).width) 0 →
    Vacant s L g → Vacant t L g

namespace Arena
variable {v : Arena S B} {x : Pod S B} {L : Lamps B} {P : v.Envelope L}

/-- Escort condition for Legacy honoring. Use in addition to
Fits (wharf/geometry) and appointment validity. -/
def Appointment.Warrant (a : Appointment P) (i : v.Ramp x) :=
  x.edict.st.Adjusted ∧
  VacancyLift x.edict.st v.wheel L ∧
  ∃ c : Caller x L, c.Calls v.mask ∧ c.Noon ∧
    ∀ k, Escort (a.month k) i c

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
