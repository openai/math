module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Basic
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Comparison theorem: height conclusion

Positive constant may depend on the realization with its bases, the coefficient
number field, and the degree. The stronger finite-type bound allows varying
coefficient number field of bounded degree, using joint affine height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Arith

namespace Groups.RSys

variable {F : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  (X : Sys F n)

/-- Includes P1 thm:G(v) for a realization. -/
structure HeightResults : Prop where
  fixed (K : IntermediateField ℚ ℂ) [NumberField K] (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, 1 ≤ B →
      ∀ R : MvPolynomial (Bool × n × n) K,
        R.totalDegree ≤ d → (∀ i, height (R.coeff i) ≤ B) →
        MvPolynomial.aeval (glEntries X.P) R ≠ 0 →
          Real.exp (-c * B) ≤ ‖MvPolynomial.aeval (glEntries X.P) R‖
  measure : HasFiniteMeasure (glEntries X.P)

/-- Comparison for Galois-stable rational subspaces. -/
def PeriodStability : Prop :=
  ∀ W : Submodule ℂ (n → ℂ), DefinedOver ℚ (W : Set (n → ℂ)) →
    (∀ ℓ σ, MatStable (X.rho ℓ σ).val W) →
      DefinedOver F (X.dRSub W : Set (n → ℂ))

end Groups.RSys

namespace MumfordTate

def HeightAll (geo : GeoPred) : Prop :=
  AllSys geo (fun _ _ _ _ _ X ↦ X.HeightResults)

def PeriodStabilityAll (geo : GeoPred) : Prop :=
  AllSys geo (fun _ _ _ _ _ X ↦ X.PeriodStability)

/-- Rigidity and stable-subspace comparison imply the period estimates. -/
def G.HeightClaim : Prop :=
  ∀ geo, GeoClosed geo → D.AllRigid geo → PeriodStabilityAll geo → HeightAll geo

end MumfordTate
end OAI.NumberTheory.Transcendence
