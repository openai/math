module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Beam
public import OAI.NumberTheory.Langlands.Cabinet
import OAI.NumberTheory.Langlands.ProbWindow
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Cabinet rays are beams
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet

open EN ArithmeticGeometry.Langlands.Adic

variable [Env] [ProbeAPI] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {ρ : ℝ}
  (C : Cabinet Ω p ρ)
variable (sm : SmoothingAPI.{0}) {d : Drift p} (k : Probe Ω d) (x : d.T.X)

lemma normal {t : ℝ} (ht : 0 ≤ t) : C.screen.Normal (C.ray k x t) :=
  (ProbeAPI.straight k (C.chip _) x).normal C.solid ht

lemma path_zero : C.path k x 0 = 0 := by
  unfold path ray
  rw [(ProbeAPI.straight ..).start, C.screen.zero]

lemma dist_path {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (C.path k x t) (C.path k x u) = |t-u| * √(ρ * logCard k.T) := by
  rw [path, path, (C.normal k x ht).tight.dist_eq (C.normal k x hu).tight,
    ray, (ProbeAPI.straight ..).speed ht hu, C.rate]

lemma isBTRay : IsBTRay 0 (C.path k x) where
  start := C.path_zero k x
  dist ht hu := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, C.dist_path k x ht hu]
    have h := C.dist_path k x le_rfl zero_le_one
    rw [C.path_zero, zero_sub, abs_neg, abs_one, one_mul] at h
    rw [h]

include sm in
theorem beam (w : PosReal) : C.bank.Beam k x w (C.flag k x w) := by
  intro t ht a
  change BTWin.clip _ _ _ = _
  let v := (C.sys.vertical w)
  let f := C.flag k x w
  have h : smth 0 w (C.path k x (t * w.val)) = dilate w.val (coneAdd v (dilate t f)) := by
    rw [sm.smth_ray_eq w (C.isBTRay k x) (mul_nonneg ht w.property.le), sm.smth_self,
      dilate_coneAdd _ _ w.property.le, dilate_dilate _ w.property.le ht, mul_comm t]
    rfl
  rw [← sm.ge_smth, h, Score2.dilate_eq]
  simpa only [mul_div_cancel_right₀ _ w.property.ne'] using!
    Score.ge_scale (coneAdd v (dilate t f)).toScore w.property (a * w.val)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet
