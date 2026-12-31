module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Paper 3 Theorem 1.1: Mathlib front

The GRH assertion phrased entirely over Mathlib's adèle ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront

open NumberField IsDedekindDomain

open scoped Classical

local notation "P" K:arg => HeightOneSpectrum (𝓞 K)
local notation "Kv" K:arg v:arg => HeightOneSpectrum.adicCompletion K v
local notation "A" K:arg => AdeleRing (𝓞 K) K
local notation "q" v:arg => Ideal.absNorm (HeightOneSpectrum.asIdeal v)

/-- Hecke GRH (`thm:grh`).

For each number field and continuous unitary idèle class character χ, we get:
* the local inclusions j and uniformizers π;
* for Re(s)>1 the L-function defined by its Euler product;
* its meromorphic continuation (L), analytic on the open strip;
* all zeros on that strip on the critical line. -/
def HeckeGRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : (A K)ˣ →ₜ* ℂˣ),
    (∀ z, ‖(χ z : ℂ)‖ = 1) →
    (∀ z : Kˣ, χ (Units.map (algebraMap K (A K)) z) = 1) →
    ∃ (j : ∀ v : P K, (Kv K v)ˣ → (A K)ˣ) (L : ℂ → ℂ),
      (∀ v x, (j v x).val.1 = 1 ∧ (j v x).val.2 v = x ∧ ∀ w, w ≠ v → (j v x).val.2 w = 1) ∧
      (∀ v : P K, ∃ x : (Kv K v)ˣ, ‖x.val‖ = (q v : ℝ)⁻¹) ∧
      (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ L s ∧ L s ≠ 0 ∧
        ∀ (π : ∀ v : P K, (Kv K v)ˣ), (∀ v, ‖(π v).val‖ = (q v : ℝ)⁻¹) →
          HasProd (fun v =>
            if ∀ x, ‖Units.val x‖ = 1 → χ (j v x) = 1 then
              (1 - (χ (j v (π v)) : ℂ) * (q v : ℂ) ^ (-s))⁻¹
            else 1) (L s)) ∧
      Meromorphic L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s ∧ (L s = 0 → s.re = 1 / 2))

end OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront
