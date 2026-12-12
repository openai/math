module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Protocol
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodLevels
public import OAI.NumberTheory.Transcendence.Arith.Local.Action

/-!
# Sensor obligation in the Frobenius argument

The contract that the jet and sensor arguments must prove.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L Filter Matrix Arith.Local

/-- `g` matches an actual geometric Frobenius at `κ`. -/
def MatchesFrob {p : ℕ} [Fact p.Prime]
    (κ : qbar →+* ℂ_[p]) (g : GQ) : Prop :=
  ∃ φ : GQp p, IsGeoFrob φ p ∧ ∀ x, κ (g x) = φ • κ x

/-- The impossibility of a two-step protocol, for a measured space.
The space, slot count, basic stretch exponent and mass/lift charges are
chosen before `p`. -/
def Sensor : Prop :=
  ∀ (T F : Type) [DecidableEq T] [Fintype T] [DecidableEq F] [Fintype F] [Nonempty T]
    (C : Core T F) (ρ : GQ →* GL T ZHat) (_ : AllLevels C ρ),
  ∀ (s f H : ℕ), 0 < s → 0 < f → 2 ≤ H →
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    GoodLevels C ρ p →
    ∀ κ : qbar →+* ℂ_[p],
    ∀ A : GL T ℂ_[p], CrystalGauge C A →
    ∀ g : GQ, MatchesFrob κ g →
    ProtocolBound s f H C.P ρ κ A g

end OAI.NumberTheory.Transcendence.MumfordTate.F
