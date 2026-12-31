module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EdgePay

/-!
# Diagonal pulse prices

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable (v)

/-- Ordinary root eligible for issuing. -/
structure Post (b : v.FareTag) (m : v.Years → Marker) (Y : v.Years → Tokens) : Prop where
  allowed : Allowed v.st.U v.st.K v.st.F Y
  trim : v.st.trim Y
  width : ∀ᶠ y in v.st.U.f, (Y y).width = b.year y
  ink : ∀ᶠ y in v.st.U.f, (Y y).Plain ∧ (v.st.K y).Marked (Y y) (m y) ∧ (m y).For v.F ∧ v.st.Gate (m y)

/-- Annual deltas. -/
abbrev Noise := ∀ y : v.Years, v.turret.M y.1 → ℝ

/-- Noise budget is negligible in marker units, at any picker. -/
def Quiet (m : v.Years → Marker) (δ : v.Noise) :=
  ∀ u : v.Pick, Tendsto (fun y => δ y (u y.1) / v.st.unit m y) v.st.U.f (𝓝 0)

/-- Fee criterion on local bid. -/
def Shallow {B : Bench} {Y : B.N} (p : Lamp B) (U : p.Cut Y) (e : ℝ) (g : TokenBid Y) :=
  g.valid p U ∧ TurnedVia g.coin g.trim ∧ g.loss p U ≤ e

variable {v}

abbrev TokensBid (Y : v.Years → Tokens) :=
  ∀ y, TokenBid (v.machine.V y (Y y))

def coins {Y : v.Years → Tokens} (g : TokensBid Y) : Coins v.machine Y :=
  fun y => (g y).coin

namespace Envelope
variable (P)

def GoodBid {Y : v.Years → Tokens} (b : v.FareTag) (δ : v.Noise) (u : v.Pick) (g : TokensBid Y) :=
  ∀ᶠ y in v.st.U.f, Shallow (P.lamp u y)
    ((P.office u).duo.hi b.yaw y (Y y)) (δ y (u y.1)) (g y)

/-- If can mint a bid at the marker (coin turned via a shave; shave valid and loss within
budget), obtain price criterion needed for issuing pulses. -/
structure Current (m : v.Years → Marker) (b : v.FareTag) (δ : v.Noise) : Prop where
  free {Y} (u : v.Pick) : v.Post b m Y →
    ∀ᶠ y in v.st.U.f, (P.lamp u y).Free ((P.office u).duo.hi b.yaw y (Y y))
  check {Y} (u : v.Pick) (g : TokensBid Y) : v.Post b m Y → P.GoodBid b δ u g →
    SingleCheck v.st (P.office u).duo v.head b.width b.yaw (coins g)

def Flows (d : v.Dew) :=
  ∀ m (δ : ℕ → v.Noise), (∀ᶠ n in atTop, v.Quiet m (δ n)) →
    ∀ t t', Dew.Twin v t t' →
      ∀ᶠ k in v.turret.slow, ∀ l : v.turret.Long k,
        P.Current m (d.thaw t l + t') (fun y => δ (k y.1) y)

end Envelope
end Arena

class CurrentLaw : Prop where
  flows {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} (d : v.Dew) :
    a.Ground n → a.Issued → a.Vehicle → P.Flows d

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
