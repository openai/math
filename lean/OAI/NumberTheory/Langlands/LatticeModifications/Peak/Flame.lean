module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Dawn.Burner

/-!
# Peak Axis: payment criterion for Dawn forge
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

def Dies (u : v.Pick) (w : Qty) (b : v.Yaw)
    {N} {Y : Fin N → v.Years → Tokens} {E : Battery v.machine}
    (f : ∀ j, StepOp (Y j) E) :=
  ∀ c x a, v.F.supports x →
    v.m.Q.Protected (qr (v.head.label x a)) c →
    Band.Covers v.head.live N (v.bill c) x a w b →
    Band.Late v.st v.st.Open (P.office u).duo (v.bill c) x a b
      (fun j => Op.ofStep (f j))

def Burns (d : Dawn v) (s : Stock v) (n : ℕ)
    (W : v.Years → Tokens) (k : v.Years → ℕ) (t : ℚ) (late : Prop) :=
  ∀ (u : v.Pick) {Y : Fin (n+1) → v.Years → Tokens} {E : Battery v.machine}
    (f : ∀ j, StepOp (Y j) E),
    Schedule.SetUp v.st (d.rate t) Y E →
    (d.forge s n).Runs v.st W k (selection u) t f →
    WalksFee v.st (P.office u).duo v.head (d.rate t).width (d.rate t).yaw f ∧
    (late → P.Dies u (d.rate t).width (d.rate t).yaw f)

def Flame (d : Dawn v) (s : Stock v) (n : ℕ) :=
  ∀ W, Reserve v.st W →
    P.Burns d s n W (fun _ => 1) 1 True ∧
    Slow v.st.U fun k =>
      ∀ t, 0 < t → P.Burns d s n W k t False

end Envelope
end Arena

class FlameLaw : Prop where
  flame {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} (d : Arena.Dawn v) (s : Arena.Stock v) :
    a.Ground n → (∀ u, (a.month u).Earn s) → a.Vehicle → P.Flame d s n

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
