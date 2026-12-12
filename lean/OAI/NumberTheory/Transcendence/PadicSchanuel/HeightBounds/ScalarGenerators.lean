module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
public import OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.Certificates

/-!
# Bounds for powered scalar generators

State the uniform estimates that leave enough decay to sum infinite expansions in powers
of the scalar generators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds

section
open Calibration PolyAction

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N : ℕ}

structure Kit (M : Marks A i N) (arc : Bool) (s W K : ℝ) : Prop where
  root (U q) (j : ℤ) :
    ScalarBound (heightBudget M arc s) (fun S => TorusPaths.maskOne U (M.root arc S) q ^ j) 0
      (C.k i * (|(j:ℝ)| / N + 10)) (C.k i * (|(j:ℝ)| / N + 10))
  mono (U) (hu : ThetaLimit.u ∈ U) (m) (fits : Fits arc (C.k i) C.a m) (pos : 0 < m .u) (q) (h : ℕ) :
    ScalarBound (heightBudget M arc s) (fun S => monoEval m (TorusPaths.maskOne U (M.root arc S)) ^ h)
      (h / (N:ℝ)) (K - (W + m q) * h / N) 0
  choose (j : ℤ) (h : ℕ) :
    ScalarBound (heightBudget M arc s) (fun _ => (Ring.choose ((j:ℚ)/N) h : ℚ))
      0 (|(j:ℝ)| / N + 2 * h) 0

end

open Calibration Filter

def GeneratorBoundsExist : Prop :=
  ∀ {I : Type} {p n L : ℕ} [Fact p.Prime]
    {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet C z t tc L} {B : Base P}
    (A : Preset B) (arc : Bool) (s : ℝ), s ∈ C.interval →
    ∀ (W : ℝ), 0 ≤ W →
    ∀ᶠ i in C.U, ∀ (N : ℕ) [NeZero N] (M : Marks A i N), ∃ K, 0 ≤ K ∧ Kit M arc s W K

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
