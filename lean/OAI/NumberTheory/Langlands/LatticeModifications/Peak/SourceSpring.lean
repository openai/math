module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Heat
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Current

/-!
# Fixed Hero coin test

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

namespace Envelope
variable (P)

def failCost (u : v.Pick) {Y} (g : TokensBid Y) (A : v.Years → Tokens) (m : v.Years → Marker)
    (c : Bool) (a b : v.Sky) (y : v.Years) :=
  (P.lamp u y).ν (CoinFail ((P.cloud u).cut a c) ((P.cloud u).cut (a+b) c)
    (coins g y) (A y)) / v.st.unit m y

def slackCost (u : v.Pick) {Y} (g : TokensBid Y) (A : v.Years → Tokens) (m : v.Years → Marker)
    (a b : v.Sky) (y : v.Years) :=
  (P.lamp u y).ν (CoinSlack ((P.cloud u).hi a) ((P.cloud u).lo a) ((P.cloud u).lo (a+b))
    (coins g y) (A y)) / v.st.unit m y

/-- Single-coin pricing criterion with wide context. High rate free on root. Minting gets
vanishing price defects at clear or bright as appropriate (ordinary contexts). -/
structure Spring (m : v.Years → Marker) (b : v.FareTag) (δ : v.Noise) : Prop where
  free {Y} (u : v.Pick) : v.Post b m Y →
    ∀ᶠ y in v.st.U.f, (P.lamp u y).Free ((P.office u).duo.hi b.yaw y (Y y))
  check {Y} (u : v.Pick) (g : TokensBid Y) : v.Post b m Y → P.GoodBid b δ u g →
    ∀ x a A m', v.clear x a → OrdMark v.wide x A m' → Fits v.wide A m' Y →
      (∀ c, Tendsto (P.failCost u g A m' c a (v.horizon b.yaw)) v.st.U.f (𝓝 0)) ∧
      (v.bright x a → Tendsto (P.slackCost u g A m' a (v.horizon b.yaw)) v.st.U.f (𝓝 0))

end Envelope
end Arena

class SpringLaw : Prop where
  spring {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
    {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
    {n : ℕ} {a : Arena.Appointment P} :
    a.Ground n → a.Issued → a.Vehicle →
      ∀ b m δ, v.priced b → v.head.Live b → b.yaw.2 = 0 → v.Quiet m δ → P.Spring m b δ

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
