module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Port
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Mesh
public import OAI.Analysis.Harmonic.CircleMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinates for comparison

At infinity the angle directly gives root arguments.
At a finite prime using a lift, we use the valued topology for evaluation,
and give a port in terms of root arguments in that field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open MeasureTheory
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice PeriodBounds Puiseux

open scoped OAI.Analysis.Harmonic in
/-- Places angles. -/
abbrev hue (J : Type) [Fintype J] : Measure (J → Circle) :=
  Measure.pi fun _ => OAI.Analysis.Harmonic.circleMeasure

variable {J K : Type} [Field K]

def Puiseux.tint (e : J → ℕ+) (W : J → ℝ) (θ : J → Circle) : J → ℂ :=
  fun j => (rad e W j : ℂ) * θ j

theorem Puiseux.norm_tint (e : J → ℕ+) (W : J → ℝ) (θ : J → Circle) (j : J) :
    ‖tint e W θ j‖ = rad e W j := by
  simp [tint,(rad_pos e W j).le]

def Port.tinted (σ : K →+* ℂ) (e : J → ℕ+) (W : J → ℝ) (θ : J → Circle) :
    Port J K .arch := ⟨σ, tint e W θ⟩

variable [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : ℕ} [Fact p.Prime]

abbrev SpreadDescent := WithAbs (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (F := ℂ))

def glaze (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p) : ℂ_[p] →+* SpreadDescent :=
  (WithAbs.equiv _).symm.toRingHom.comp L.ι

theorem norm_glaze (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p) (x : ℂ_[p]) : ‖glaze L x‖ = ‖x‖ := L.norm x

def Port.frozen (box : DenseValueField) (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p) (σ : K →+* ℂ_[p]) (z : J → SpreadDescent) :
    Port J K (.frost box) := ⟨(glaze L).comp σ,z⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
