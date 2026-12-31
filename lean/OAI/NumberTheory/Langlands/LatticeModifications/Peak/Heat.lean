module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Plan

/-!
# Peak Axis: fixed refinement price, including broader assay widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter PIT.Forge


namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

namespace Envelope
variable (P)

def cloud (u : v.Pick) : Duplex (P.lamp u) v.Sky :=
  ⟨v.clear, fun b => P.cut u b.1 b.2⟩

def Simmer (d : Dawn v) (s : Stock v) (n : ℕ)
    (W : v.Years → Tokens) (k : ℕ) (t : ℚ) :=
  ∀ (u : v.Pick) {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
    (f : ∀ j, StepOp (Y j) E),
    (∀ᶠ y in v.st.U.f, Pairwise (fun j l => Disjoint (Y j y) (Y l y))) →
    (d.forge s n).Runs v.st W (fun _ => k) (selection u) t f →
    WalksFee v.wide (P.cloud u) v.sky.head
      (d.rate t).width (v.horizon (d.rate t).yaw) f

def Heated (d : Dawn v) (s : Stock v) (n : ℕ) :=
  ∀ W, Reserve v.st W →
    P.Burns d s n W (fun _ => 1) 1 True ∧
    ∀ k t, 0 < t → (count k t : ℚ) * mesh k = t → P.Simmer d s n W k t

end Envelope
end Arena

class HeatLaw : Prop where
  heat {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} (d : Arena.Dawn v) (s : Arena.Stock v) :
    a.Ground n → (∀ u, (a.month u).Earn s) → a.Vehicle → P.Heated d s n

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
