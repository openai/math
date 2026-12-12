module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure
public import OAI.NumberTheory.Transcendence.MumfordTate.G.InputDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodLevels
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale

/-!
# Measurement coverage hypothesis for the Frobenius argument

In addition to ordinary measurements, we need good reduction on both
sides (gauge and covers). The goal is to show that the two Frobenii
(auxiliary ℓ-adic geometric; crystalline via p-adic comparison) are
compatible.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L Filter Matrix

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- A realization Frobenius arises in a crystal gauge on the measurement.
The embedding is allowed to depend on the prime and place. -/
def Visible (φ : Phi) (X : Sys ⊥ T) (C : Core T F) (p : Nat.Primes) : Prop :=
  ∀ ι : qbar →+* PadicAlgCl p,
    ∃ (A : GL T (PadicAlgCl p)) (j : PadicAlgCl p →+* ℂ),
      (∀ x, j (ι x) = x) ∧
      GeneralLinearGroup.map j A = X.cr φ p ι ∧
      CrystalGauge C (GeneralLinearGroup.map (algebraMap _ ℂ_[p]) A)

/-- Extra measurement condition. -/
def Coverage (φ : Phi) : M.Append :=
  fun _ _ _ _ _ _ _ X C ρ =>
    ∀ᶠ p : Nat.Primes in cofinite, GoodLevels C ρ p ∧ Visible φ X C p

/-- Unramifiedness for all geometric systems. -/
def GoodEtaleAll (geo : GeoPred) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => X.GoodEtale)

/-- Goal of the Frobenius argument: unramifiedness and trace (even
characteristic polynomial) compatibility for all geometric systems.
This includes mixed and subquotient systems; a mild strengthening of §F. -/
def Theorem : Prop :=
  ∀ geo t φ, G.Geometry geo t φ → M.Measures geo t (Coverage φ) →
    GoodEtaleAll geo ∧ TraceAgreementAll geo φ

end OAI.NumberTheory.Transcendence.MumfordTate.F
