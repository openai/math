module

import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Asymptotic homothety for flags
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Push

open Filter Topology OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {X Y : Type*} [Flags X] [Flags Y]
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {f : ι → Obj X → Obj Y} {c : ℝ}
variable (hf : ∀ i, Push c (f i))
variable (h : ∀ U V, Tendsto (fun i => gap (f i U) (f i V)) l (𝓝 (c * gap U V)))

include hf h

theorem gap_push_tendsto (x y : X) :
    Tendsto (fun i => gap (push (f i) x : Y) (push (f i) y)) l (𝓝 (c * gap x y)) := by
  simp_rw [← integral_gap_cut]
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => c * gap (cut x t) (cut y t)) ?_ ?_
    ((integrable_gap_cut x y).const_mul c) ?_
  · exact Eventually.of_forall fun _ => (integrable_gap_cut ..).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..), (hf i).cut_push, (hf i).cut_push]
    exact (hf i).gap_le ..
  · apply Eventually.of_forall
    intro t
    simpa only [(hf _).cut_push] using h (cut x t) (cut y t)

theorem call_push_tendsto (x y : X) (s : ℝ) :
    Tendsto (fun i => call (push (f i) x : Y) (push (f i) y) s)
      l (𝓝 (c * call x y s)) := by
  simpa only [call, (hf _).push_shift] using gap_push_tendsto hf h y (shift x s)

theorem dist_push_sq_tendsto (x y : X) :
    Tendsto (fun i => dist (push (f i) x : Y) (push (f i) y) ^ 2)
      l (𝓝 (c * dist x y ^ 2)) := by
  simp_rw [← area_bt, area]
  rw [mul_left_comm c, ← integral_const_mul]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => c * (call x y t + call y x t)) ?_ ?_
    ((Integrable.add (integrableOn_call x y 0) (integrableOn_call y x 0)).const_mul c) ?_
  · exact Eventually.of_forall fun _ =>
      (Integrable.add (integrableOn_call ..) (integrableOn_call ..)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (add_nonneg (call_nonneg ..) (call_nonneg ..)), mul_add]
    exact add_le_add ((hf i).call_push_le ..) ((hf i).call_push_le ..)
  · refine Eventually.of_forall fun s => ?_
    rw [mul_add]
    exact (call_push_tendsto hf h ..).add (call_push_tendsto hf h ..)

end OAI.NumberTheory.ShaFiniteness.Push
