module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Rotation
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail

/-!
# Tails under return scripts
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open CAT MeasureTheory

variable {ι Γ X : Type*} [MetricSpace X] [Space X] [WSpace X] [Tail X] [WTail X]

lemma RotationTree.tailNorm_run_le (p : RotationTree ι Γ) (i : ι) {act : Γ → X → X} (s : ℝ)
    (h : ∀ γ x y, tailNorm (act γ x) (act γ y) s ≤ tailNorm x y s) (x y : X) :
    tailNorm (p.run i act x) (p.run i act y) s ≤ tailNorm x y s := by
  -- As in dist_run_le.
  refine p.run_rel (R := fun u v => tailNorm u v s ≤ tailNorm x y s) ?_ ?_ ?_ i le_rfl
  · intro γ u v huv
    exact (h γ u v).trans huv
  · intro t u v u' v' huv huv'
    refine (tFee_chord_le' ..).trans ((add_le_add
      (mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left huv' t.2.1)).trans ?_)
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    refine (tailNorm_wCenter_le ..).trans ?_
    calc
      _ ≤ ∫ _z : Circle, tailNorm x y s ∂circleMeasure :=
        integral_mono (loop_integrable (continuous_tailNorm u.continuous v.continuous continuous_const))
          (integrable_const _) huv
      _ = _ := by simp

lemma BoundaryRotation.tailNorm_run_le (p : BoundaryRotation Γ) {act : Γ → X → X} (s : ℝ)
    (h : ∀ γ x y, tailNorm (act γ x) (act γ y) s ≤ tailNorm x y s) (x y : X) :
    tailNorm (p.run act x) (p.run act y) s ≤ tailNorm x y s := by
  simpa only [RotationTree.brush_run] using (RotationTree.brush fun _ => p).tailNorm_run_le () s h x y

end OAI.NumberTheory.Transcendence.Schanuel.Return
