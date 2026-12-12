/-
Elementary symmetric frequency calculation, *p-adic Schanuel* appendix, L11320–323.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # Central list arithmetic for quinary tests
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison

def Central : Prop :=
  ∀ h : ℕ,
    let K : ℕ := 5 ^ h
    let S := Set.Icc (-((K:ℤ)-1) / 2) (((K:ℤ)-1) / 2)
    Set.BijOn (fun m : ℤ => (m : ZMod K)) S Set.univ ∧
    ∀ m ∈ S, -m ∈ S ∧
      ∀ k : ℝ, 0 < k →
        ‖2 * Real.pi * Complex.I * m / k‖ ≤ Real.pi * K / k ∧
        ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ q : ℂ, ‖q-1‖ ≤ t / (4*(K:ℝ)^2) →
          ‖K * m * Complex.log q / (k * t)‖ ≤ 1 / k

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
