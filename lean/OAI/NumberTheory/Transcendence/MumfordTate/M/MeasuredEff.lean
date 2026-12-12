module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Pre
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure

/-!
# Measurement input to the algorithm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Arith.Local Betti

/-- Integral representation compatible with realization from gauges. -/
def Setup.Accompanies (S : Setup) (ρ : GQ →* GL S.T ZHat) : Prop :=
  ∀ (ℓ : Nat.Primes) (σ : GQ) (g : Gauge (algebraMap ℚ ℂ)),
    S.universal.T g =
      GeneralLinearGroup.map (stdEmb ℓ) ((S.atPt S.a).etTrans ℓ σ S.b S.b) →
    S.univ.T g = realize ρ ℓ σ

/-- Archimedean completion and existence of levels realizing the
étale representation, for any weak premeasurement. -/
def MeasuredEff : Prop :=
  ∀ [StiffGeometry] {S : Setup} {p : Nat.Primes} (_ : S.Weak p),
    ∃ A s η, ∃ (H : S.P.Complete A s η), ∃ ρ : GQ →* GL S.T ZHat,
      Continuous ρ ∧ L.AllLevels H.core ρ ∧ S.Accompanies ρ

end OAI.NumberTheory.Transcendence.MumfordTate.M
