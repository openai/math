module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuationSection
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volumes of generators over a valued field

Hold the port layout, coefficient matrix, temperature and direction fixed.
The normalized log cost of realizing the generator at distance tending to
infinity defines the volume. Multiplying by the number of rows gives the total.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor ThermalPrice Filter Topology
open scoped Classical

structure ValuedVolumeData where
  /-- λ, thermal parameter -/
  t : ℝ
  price : NonarchimedeanPrice ℂ t
  side : Side

def ValuedVolumeData.flip (b : ValuedVolumeData) : ValuedVolumeData := { b with side := b.side.flip }
def ValuedVolumeData.hub (b : ValuedVolumeData) (h : ℝ) : Plane := b.side.hub h

theorem ValuedVolumeData.tpos (b : ValuedVolumeData) : 0 < b.t := b.price.tpos

@[simp] theorem ValuedVolumeData.flip_t (b : ValuedVolumeData) : b.flip.t = b.t := rfl
@[simp] theorem ValuedVolumeData.flip_price (b : ValuedVolumeData) : b.flip.price = b.price := rfl
@[simp] theorem ValuedVolumeData.flip_side (b : ValuedVolumeData) : b.flip.side = b.side.flip := rfl

@[simp] theorem ValuedVolumeData.flip_flip (b : ValuedVolumeData) : b.flip.flip = b := by simp [ValuedVolumeData.flip]

namespace Gen

variable {X : Type}

/-- Exponential price at a finite hub. -/
def faceₚ (g : Gen X) [Finite X] (b : ValuedVolumeData) (h : ℝ) : ℝ :=
  if _ : Nonempty X then
    b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat)
  else 0

/-- Prelimit expression. -/
def feeₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) (h : ℝ) : ℝ :=
  Real.log (g.faceₚ b h) - h * Real.log (Fintype.card X)

/-- Volume per dimension, infimum along the hub line; zero for empty register. -/
def volₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) : ℝ :=
  ⨅ h, g.feeₚ b h

/-- Total volume. -/
def totalₚ (g : Gen X) [Fintype X] (b : ValuedVolumeData) : ℝ :=
  Fintype.card X * g.volₚ b

variable (g : Gen X) (b : ValuedVolumeData) (h : ℝ)

theorem face_eqₚ [Finite X] [Nonempty X] :
    g.faceₚ b h = b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat) :=
  dite_eq_left ‹_›

theorem face_posₚ [Finite X] [Nonempty X] : 0 < g.faceₚ b h := by
  rw [face_eqₚ]
  exact b.price.pos _ g.vec_ne

theorem face_emptyₚ [Finite X] [IsEmpty X] : g.faceₚ b h = 0 := by
  rw [faceₚ, dite_eq_right (not_nonempty_iff.mpr ‹_›)]

variable [Fintype X]

theorem fee_emptyₚ [IsEmpty X] : g.feeₚ b h = 0 := by
  simp [feeₚ, face_emptyₚ]

theorem vol_emptyₚ [IsEmpty X] : g.volₚ b = 0 := by
  simp [volₚ, fee_emptyₚ]

theorem total_emptyₚ [IsEmpty X] : g.totalₚ b = 0 := by
  simp [totalₚ]

theorem fee_massₚ {w : ℝ} (hw : 0 < w) :
    SumAsymptotics.mass (Fintype.card X) (g.feeₚ b h) w h = g.faceₚ b h ^ w⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [face_emptyₚ, Real.zero_rpow, hw.ne']
  · exact SumAsymptotics.mass_rpow (by positivity) (g.face_posₚ b h) hw

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
