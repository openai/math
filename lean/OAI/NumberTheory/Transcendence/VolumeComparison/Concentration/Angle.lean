module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint

/-!
# Angles under Puiseux projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.Analysis.Harmonic MeasureTheory

def phaseRoot (n : ℕ+) (z : Circle) : Circle :=
  Circle.exp (Complex.arg z / (n : ℕ))

theorem measurable_phaseRoot (n : ℕ+) : Measurable (phaseRoot n) := by
  unfold phaseRoot
  fun_prop

theorem phaseRoot_pow (n : ℕ+) (z : Circle) : phaseRoot n z ^ (n : ℕ) = z := by
  rw [phaseRoot, ← Circle.exp_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

theorem circle_pow (n : ℕ+) :
    MeasurePreserving (fun z : Circle => z ^ (n : ℕ)) OAI.Analysis.Harmonic.circleMeasure OAI.Analysis.Harmonic.circleMeasure :=
  -- cf. Measure.measurePreserving_zpow
  MonoidHom.measurePreserving (f := powMonoidHom (n : ℕ))
    (continuous_pow _) (fun z => ⟨_,phaseRoot_pow n z⟩) rfl

variable {J : Type}

def hueRoot (e : J → ℕ+) (θ : J → Circle) (j : J) := phaseRoot (e j) (θ j)

theorem measurable_hueRoot (e : J → ℕ+) : Measurable (hueRoot e) :=
  Measurable.of_eval fun j => (measurable_phaseRoot (e j)).comp (measurable_pi_apply j)

theorem hue_pow [Fintype J] (e : J → ℕ+) :
    MeasurePreserving (fun θ j => θ j ^ (e j : ℕ)) (hue J) (hue J) :=
  measurePreserving_pi _ _ (fun j => circle_pow (e j))

end OAI.NumberTheory.Transcendence.VolumeComparison
