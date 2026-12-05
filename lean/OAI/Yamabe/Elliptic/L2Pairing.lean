module

public import OAI.Yamabe.NormedInstances.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

namespace OAI

/-! # The L² pairing -/

namespace Yamabe.Elliptic

open Yamabe.Manifolds MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E V : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The L² pairing with respect to a base metric `g` and bundle metric `h`. -/
@[expose] public noncomputable def l2Pairing (g : Riemannian X) (h : X → Gram V) (u v : X → V) : ℝ :=
  ∫ x, h x (u x) (v x) ∂g.volumeMeasure

public section

variable (g : Riemannian X) (h : X → Gram V)

@[simp] theorem l2Pairing_zero_left (v : X → V) : l2Pairing g h 0 v = 0 := by
  simp [l2Pairing]

@[simp] theorem l2Pairing_zero_right (u : X → V) : l2Pairing g h u 0 = 0 := by
  simp [l2Pairing]

theorem l2Pairing_neg_left (u v : X → V) : l2Pairing g h (-u) v = - l2Pairing g h u v := by
  simp [l2Pairing, integral_neg]

theorem l2Pairing_neg_right (u v : X → V) : l2Pairing g h u (-v) = - l2Pairing g h u v := by
  simp [l2Pairing, integral_neg]

theorem l2Pairing_smul_left (r : ℝ) (u v : X → V) :
    l2Pairing g h (r • u) v = r * l2Pairing g h u v := by
  simp [l2Pairing, integral_const_mul]

theorem l2Pairing_smul_right (r : ℝ) (u v : X → V) :
    l2Pairing g h u (r • v) = r * l2Pairing g h u v := by
  simp [l2Pairing, integral_const_mul]

end

end Yamabe.Elliptic

end OAI
