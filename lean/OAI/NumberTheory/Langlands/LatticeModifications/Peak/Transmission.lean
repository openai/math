module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License

/-!
# Peak Driver: two transmission criteria
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall


class AxisLaw : Prop where
  rise [Serre.Available.{0}] {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → a.Issued → a.Vehicle →
    P.edict.GridRenew n ∧ P.edict.Rise ∧
      ∀ d z, v.m.Q.Protected (Lab.qr z) d → P.crew.Cure P.edict (v.bill d) z

class CastingLaw : Prop where
  ready [Serre.Available.{0}] {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → a.Issued → a.Vehicle → P.edict.Rise → P.crew.Ready P.edict

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
