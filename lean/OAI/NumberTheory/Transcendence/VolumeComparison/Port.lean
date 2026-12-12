module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData

/-!
# Arguments to evaluation for comparison

Archimedean phases, or in a valued field extension at p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

namespace PeriodBounds.ValuationType

/-- The field with the selected topology. -/
abbrev Top : ValuationType → Type
  | .arch => ℂ
  | @frost _ _ => WithAbs (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (F := ℂ))

instance instNF : (f : ValuationType) → NormedField f.Top
  | .arch => (inferInstance : NormedField ℂ)
  | @frost _ _ => (inferInstance : NormedField (WithAbs (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (F := ℂ))))

abbrev down : (f : ValuationType) → f.Top ≃+* ℂ
  | .arch => RingEquiv.refl _
  | @frost _ _ => WithAbs.equiv _

@[simp] theorem v_down (f : ValuationType) (z : f.Top) : f.v (f.down z) = ‖z‖ := by
  cases f <;> rfl

end PeriodBounds.ValuationType

namespace VolumeComparison

open PeriodBounds Puiseux

/-- Root arguments. -/
structure Port (J K : Type) [Field K] (f : ValuationType) where
  σ : K →+* f.Top
  z : J → f.Top

namespace Port

variable {J K : Type} [Field K] {f : ValuationType} [Fintype J] (p : Port J K f)

def evalM {X Y : Type} (M : Matrix X Y (Puiseux J K)) : Matrix X Y ℂ :=
  (Puiseux.evalM p.σ p.z M).map f.down

theorem evalM_apply {X Y : Type} (M : Matrix X Y (Puiseux J K)) (x : X) (y : Y) :
    p.evalM M x y = f.down (Puiseux.eval p.σ p.z (M x y)) := rfl

end Port

end VolumeComparison

end OAI.NumberTheory.Transcendence
