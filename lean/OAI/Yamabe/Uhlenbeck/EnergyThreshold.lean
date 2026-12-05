module

public import OAI.Yamabe.Uhlenbeck.HardyClifford
public import OAI.Yamabe.Uhlenbeck.SobolevInequality

namespace OAI

/-! # Smallness threshold -/

namespace Yamabe.Uhlenbeck.Estimates

/-- Universal smallness constant in the Hardy-Dirac estimate. -/
public noncomputable def hardySmall : ℝ :=
  1 / (16000 * (1 + (32 * gnsConst)^2))

public lemma hardySmall_pos : 0 < hardySmall := by
  unfold hardySmall
  positivity

public lemma hardySmall_nonneg : 0 ≤ hardySmall := hardySmall_pos.le

public lemma hardySmall_le : hardySmall ≤ 0.0001 := by
  rw [hardySmall, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (32 * gnsConst)]

public lemma Hardy.small_formula :
    hardySmall ≤ 1 / (16000 * (1 + (32 * gnsConst)^2)) := le_rfl

end Yamabe.Uhlenbeck.Estimates

end OAI
