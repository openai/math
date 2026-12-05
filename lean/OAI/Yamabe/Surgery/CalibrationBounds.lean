module

public import OAI.Yamabe.Surgery.CalibrationTestBound
import OAI.Yamabe.Manifolds.Alternating.WedgeBound

namespace OAI

/-!
# Wedge estimates on unit tuples
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace UnitBallBound
variable {g : Gram E} {m n : ℕ} {C D : ℝ}

lemma wedge {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : U →L[ℝ] V →L[ℝ] F) (hB : ‖B‖ ≤ 1)
    {a : Alternating E U m} {b : Alternating E V n}
    (ha : UnitBallBound g C a) (hb : UnitBallBound g D b) :
    UnitBallBound g ((Nat.choose (m+n) m : ℝ) * C * D) (Alternating.wedge B a b) := by
  intro v hv
  refine (Alternating.wedge_bound B a b v
    (fun j => ha _ (fun i => hv (j i)))
    (fun j => hb _ (fun i => hv (j i)))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hB) ha.nonneg) hb.nonneg

lemma swedge {a : Alternating E ℝ m} {b : Alternating E F n}
    (ha : UnitBallBound g C a) (hb : UnitBallBound g D b) :
    UnitBallBound g ((Nat.choose (m+n) m : ℝ) * C * D) (a ⋏ᵣ b) := by
  refine ha.wedge (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) ?_ hb
  exact ContinuousLinearMap.opNorm_lsmul_le

lemma complexWedge {a : Alternating E ℂ m} {b : Alternating E ℂ n}
    (ha : UnitBallBound g C a) (hb : UnitBallBound g D b) :
    UnitBallBound g ((Nat.choose (m+n) m : ℝ) * C * D) (a ⋏ᵢ b) := by
  refine ha.wedge (ContinuousLinearMap.mul ℝ ℂ) ?_ hb
  exact ContinuousLinearMap.opNorm_mul_le ..

end UnitBallBound

lemma SignedCalibration.bound_beta (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1)
    (n : Alternating E ℂ 3) :
    UnitBallBound (SignedCalibration.ofFrame e f q l n).metric 2 (e ⋏ᵢ f) := by
  apply ((SignedCalibration.bound_e e f q l n).complexWedge (SignedCalibration.bound_f e f q l n)).mono
  norm_num [Nat.choose]

end Yamabe.Surgery

end

end OAI
