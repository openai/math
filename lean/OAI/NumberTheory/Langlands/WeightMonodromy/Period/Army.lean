module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.PassiveReading
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.LabClock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.GoodTrace
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Routing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Verse

/-!
# Deploying the army

Interface for the arithmetic input to period calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open EN Sight

variable [Env]

abbrev Run.Army (r : Run) :=
  ∀ i, Cabinet (r.Page i) r.P.p (r.divisor i)⁻¹

variable {r : Run}

abbrev Run.Army.reel (A : r.Army) :=
  BTProb.windows UFrame.omega (fun i => (A i).X)

namespace Bay

variable {b : Bay r}

/-- Identification on pieces, with either sign. -/
def Hears (A : r.Army) (s : b.Routing A.reel) (R : b.Radio) : Prop :=
  ∀ (a : Polarity) {w θ}, b.Resident w θ →
    ∀ {T : (i : ℕ) → b.Mark i → Lab finiteKit}
      (q : ∀ i m, Piece (.ofFinite (r.Page i)) (T i m))
      (z : b.B.Path → (A.reel.win w).Flags),
    (∀ p : b.B.Path, (A.reel.win w).Rep
      (fun i => (A i).screen.lineFlag a (q i (p i)) (w i))
      (z p)) →
    (s.patch θ).render w z =
      (match a with
      | .pos => (R w).pos θ (fun i m => (q i m).reading)
      | .neg => (R w).neg θ (fun i m => (q i m).compl.reading))

/-- Full arithmetic input. -/
structure Deployed (A : r.Army) (s : b.Routing A.reel) (R : b.Radio) : Prop where
  sound : s.Sound
  jensen : s.Jensen (fun i => (A i).bank)
  hears : Hears A s R
  repeats : b.Repeats R
  alert : Alert R

end Bay

def Mustered (r : Run) : Prop :=
  ∃ (A : r.Army) (b : Bay r) (s : b.Routing A.reel) (R : b.Radio),
    Bay.Deployed A s R

def MusterAPI : Prop :=
  ∀ c : Challenge, c.P.GoodTrace → ∃ t₀, ∀ h : Clock, (∀ i, t₀ ≤ h.t i) →
    Mustered ⟨h,c⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
