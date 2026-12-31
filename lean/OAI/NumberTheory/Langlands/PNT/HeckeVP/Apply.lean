module

public import OAI.NumberTheory.Langlands.PNT.HeckeVP.HeckeVallee
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.PNT.Rational
import OAI.NumberTheory.Langlands.PNT.Consequences
import OAI.NumberTheory.Langlands.PNT.Higher

/-! Applications, including passage to the trivial character. -/

public section
namespace OAI.NumberTheory.Langlands.PNT.HeckeVP

open Langlands
open _root_.Filter Real
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem trivial_case {r : Rate}
    (h : HasPrimeLaw r (ideals K) (1 : HeckeChar K).atPrime 1) :
    HasPrimeLaw r (ideals K) (fun _ => (1:ℝ)) 1 := by
  simpa [one_atPrime] using h.map Complex.reCLM

theorem apply [EulerPNT]
    (h : ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeChar K),
      χ.IsUnitary → (χ.IsNormPow → χ = 1) →
      Admissible χ.euler (if χ = 1 then 1 else 0) ∧ HasRegion χ.euler) :
    HeckePNT := by
  have char (K : Type) [Field K] [NumberField K] (χ : HeckeChar K)
      (hu : χ.IsUnitary) (ht : χ.IsNormPow → χ = 1) :
      HasPNT (ideals K) χ.atPrime (if χ = 1 then 1 else 0) := by
    obtain ⟨a,r⟩ := h _ χ hu ht
    have p := EulerPNT.standard a r
    by_cases h : χ = 1
    · rw [ite_eq_left h, Nat.cast_one] at p
      rw [ite_eq_left h]; exact p
    · rw [ite_eq_right h, Nat.cast_zero] at p
      rw [ite_eq_right h]; exact p
  have all (K : Type) [Field K] [NumberField K] :
      HasPNT (ideals K) (fun _ => (1:ℝ)) 1 :=
    trivial_case (by simpa using char K 1 (by intro; simp) (fun _ => rfl))
  have deg (K : Type) [Field K] [NumberField K] :=
    (all K).degree_one (show ∀ _ : FinPlace K, ‖(1:ℝ)‖ ≤ 1 by simp)
  exact {
    asymptotic := HasPrimeLaw.of_rat (all ℚ)
    all := all
    degree_one := deg
    neBot := fun K _ _ => ⟨by
      intro e
      have hz : ∀ᶠ v in degreeOne K, False := by rw [e]; simp
      exact (deg K).frequently one_ne_zero (by
        filter_upwards [eventually_degreeOne_iff.mp hz] with v hv
        simp [show v.q ≠ v.p.val from hv])⟩
    character := fun χ => char _ χ }

local notation "D" => HeckeChar.euler (1 : HeckeChar ℚ)

theorem sharp [EulerPNT] (h : Admissible D 1) (g : OnLine D) : SharpPrimeTheorem where
  sharp := by
    have p := EulerPNT.sharp h g
    rw [Nat.cast_one] at p
    exact HasPrimeLaw.of_rat (trivial_case p)

theorem theta_eq (X : ℝ) :
    (ideals ℚ).theta (primeCoeff D) X = primes.theta (fun _ => (1:ℝ)) X := by
  rw [← (grouping_rat _).theta]
  change (ideals ℚ).theta (1 : HeckeChar ℚ).atPrime _ = _
  simp [Size.theta, one_atPrime, Complex.real_smul]

end OAI.NumberTheory.Langlands.PNT.HeckeVP
