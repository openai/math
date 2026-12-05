module

public import OAI.Yamabe.Surgery.HardyBlockMetric
import OAI.Yamabe.Surgery.Pants.Geometry
import OAI.Yamabe.Manifolds.Gram.Basic

namespace OAI

/-!
# Pointwise bounds for the metric
-/

public section
namespace Yamabe.Surgery.HardyPoint

open Manifolds

variable {C C' k : ℝ} {x : BlockPoint}
variable {g h : Gram ((ℝ × ℝ) × (ℝ × ℝ))}

theorem mono (hg : HardyPoint C x g) (hC : C ≤ C') :
    HardyPoint C' x g :=
  have H (p : Pants) : IsGram (Pants.metric p) :=
    (Pants.metric_good p).2.self_of_nhdsWithin (Set.mem_insert _ _)
  ⟨fun v ↦ (hg.fst v).trans <| mul_le_mul_of_nonneg_right hC <|
      (H _).nonneg v,
   fun v ↦ (hg.snd v).trans <| mul_le_mul_of_nonneg_right hC <|
      (H _).nonneg v⟩

theorem of_le_mul (hg : HardyPoint C x g) (hk : 0 ≤ k)
    (hle : ∀ v, h v v ≤ k * g v v) :
    HardyPoint (k*C) x h := by
  constructor
  · intro v
    apply (mul_le_mul_of_nonneg_left (hle _) (sq_nonneg _)).trans
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.fst v) hk
  · intro v
    apply (mul_le_mul_of_nonneg_left (hle _) (sq_nonneg _)).trans
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.snd v) hk

end Yamabe.Surgery.HardyPoint

end

end OAI
