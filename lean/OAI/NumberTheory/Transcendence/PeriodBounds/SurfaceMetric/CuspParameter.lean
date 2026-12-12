module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspKernels

/-!
# q-parameter API for LevelThreeCuspData

Cutoffs at height H ↔ ball of cuspRadius. For Weld and Triad.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Set Metric Function.Periodic
open scoped UpperHalfPlane

variable {w : ℕ} {H : ℝ}

public theorem cuspRadius_pos (w : ℕ) (H : ℝ) : 0 < cuspRadius w H :=
  Real.exp_pos _

public theorem cuspRadius_strictAnti (hw : 0 < w) : StrictAnti (cuspRadius w) := by
  intro a b hab
  let z : ℂ := ⟨0,b⟩
  exact (norm_qParam w z).symm.trans_lt
    ((norm_qParam_lt_iff (Nat.cast_pos.mpr hw) a z).mpr hab)

public theorem q_ball_iff (hw : 0 < w) (τ : ℍ) (H : ℝ) :
    qParam w τ ∈ ball 0 (cuspRadius w H) ↔ H < τ.im :=
  mem_ball_zero_iff.trans (norm_qParam_lt_iff (Nat.cast_pos.mpr hw) H τ)

private theorem closed_iff (hw : 0 < w) (z : ℂ) (H : ℝ) :
    qParam w z ∈ closedBall 0 (cuspRadius w H) ↔ H ≤ z.im := by
  rw [mem_closedBall_zero_iff, norm_qParam]
  exact (cuspRadius_strictAnti hw).le_iff_ge

public theorem q_closedBall_iff (hw : 0 < w) (τ : ℍ) (H : ℝ) :
    qParam w τ ∈ closedBall 0 (cuspRadius w H) ↔ H ≤ τ.im :=
  closed_iff hw τ H

private theorem image_eq (hw : 0 < w) (A : Set ℝ) (B : Set ℂ)
    (h : ∀ z, qParam w z ∈ B ↔ z.im ∈ A) (pos : ∀ y ∈ A, 0 < y) :
    (fun τ : ℍ => qParam w τ) '' {τ | τ.im ∈ A} = B \ {0} := by
  apply Subset.antisymm
  · rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨(h τ).mpr hτ, qParam_ne_zero _⟩
  · rintro u ⟨hu,h0⟩
    have e := qParam_right_inv (Nat.cast_pos.mpr hw).ne' (show u ≠ 0 from h0)
    have hy := (h _).mp (e.symm ▸ hu : qParam w (invQParam w u) ∈ B)
    exact ⟨⟨_, pos _ hy⟩, hy, e⟩

public theorem qReach : CuspRadiusFacts where
  pos := cuspRadius_pos
  dec := cuspRadius_strictAnti
  high := q_ball_iff
  atLeast := q_closedBall_iff
  image {_} hw {H} h := image_eq hw (Ioi H) _
    (fun z => mem_ball_zero_iff.trans (norm_qParam_lt_iff (Nat.cast_pos.mpr hw) H z))
    (fun _ => h.trans_lt)
  imageClosed {_} hw {H} h :=
    image_eq hw (Ici H) _ (fun z => closed_iff hw z H) (fun _ => h.trans_le)

public theorem q_surj_ball (hw : 0 < w) (h : 0 ≤ H)
    {z : ℂ} (hz : z ∈ ball 0 (cuspRadius w H)) (h0 : z ≠ 0) :
    ∃ τ : ℍ, H < τ.im ∧ qParam w τ = z :=
  (qReach.image hw h).ge ⟨hz, h0⟩

public theorem q_surj_closedBall (hw : 0 < w) (h : 0 < H)
    {z : ℂ} (hz : z ∈ closedBall 0 (cuspRadius w H)) (h0 : z ≠ 0) :
    ∃ τ : ℍ, H ≤ τ.im ∧ qParam w τ = z :=
  (qReach.imageClosed hw h).ge ⟨hz, h0⟩

namespace LevelThreeCuspData

variable {R : LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r) (i : s.I)

public theorem zero_source : 0 ∈ (s.c i).source := by
  rw [s.source]
  exact mem_ball_self (cuspRadius_pos ..)

public theorem q_source {τ : ℍ} (hτ : 1 < τ.im) :
    qParam (s.w i) τ ∈ (s.c i).source := by
  rw [s.source]
  exact (q_ball_iff (s.pos i) τ 1).mpr hτ

public theorem param_target {τ : ℍ} (hτ : 1 < τ.im) :
    r.cap.ι (r.q (s.β i • τ)) ∈ (s.c i).target :=
  s.param i τ hτ ▸ (s.c i).map_source (s.q_source i hτ)

public theorem tip_out : s.c i 0 ∉ range r.cap.ι :=
  s.centers.le ⟨i,rfl⟩

end LevelThreeCuspData
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
