module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Vehicle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor

/-!
# Peak Axis: fuel criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter


namespace Arena.Envelope
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}


def Clears (P : v.Envelope L) (l : Launch v.machine v.Yaw) :=
  ∀ d z, v.m.Q.Protected (qr z) d →
    ∀ k, (P.office k).Washes v.st v.head (v.bill d) z l

structure Powers (P : v.Envelope L) (p : Forge v.machine)
    (θ : ℚ →+ Entry v.Years v.Yaw) : Prop extends p.Backs θ P.edict where
  early : p.Early v.st
  stocks : p.Stocks v.st P.edict.guard
  coarse (E) : Forge.Reserve v.st E →
    p.Stock v.st P.edict.guard E (fun _ => 1) ∧
    ∀ q, p.Slice v.st E (fun _ => 1) θ 1 q →
      P.bids.motion (θ 1) q ∧ P.Clears ⟨_, θ 1, q⟩

def Fueled (P : v.Envelope L) (n : ℕ) :=
  ∀ z, v.head.cone.Pos (qr z) →
    ∃ p θ, P.Powers p θ ∧ p.n ≤ n ∧ v.head.lab (θ 1) = z

end Arena.Envelope

class FuelLaw : Prop where
  fueled {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → a.Issued → a.Vehicle → P.Fueled n

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
