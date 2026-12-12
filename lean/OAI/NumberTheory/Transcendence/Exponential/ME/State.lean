module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Point

/-! # Arithmetic states

The four scaled values serving as input data to compute jets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- Scaled values E₄,E₆ and frame functions x,b of weights −1,+1. -/
@[ext]
structure FrameState where
  a : ℂ
  b : ℂ
  x : ℂ
  y : ℂ

def FrameState.map (F : FrameState) (σ : ℂ ≃ₐ[ℚ] ℂ) : FrameState :=
  ⟨σ F.a, σ F.b, σ F.x, σ F.y⟩

def Point.state (P : Point) (v : Frame) : FrameState :=
  ⟨P.A, P.B, P.s⁻¹ * xFn v P.z, P.s * bFn v P.z⟩

structure FrameState.Clears (F : FrameState) (m : ℕ) : Prop where
  a : IsIntegral ℤ F.a
  b : IsIntegral ℤ F.b
  x : IsIntegral ℤ (m * F.x)
  y : IsIntegral ℤ (m * F.y)

structure FrameState.Bound (F : FrameState) (M : ℝ) : Prop where
  a : ‖F.a‖ ≤ M
  b : ‖F.b‖ ≤ M
  x : ‖F.x‖ ≤ M
  y : ‖F.y‖ ≤ M

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
