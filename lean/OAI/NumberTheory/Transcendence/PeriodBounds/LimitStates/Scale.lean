module

public import OAI.Analysis.UltrafilterScale
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Trim

/-! Re-export API names for convenience. -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

export OAI.Analysis (Scale)

namespace Scale
export OAI.Analysis.Scale (eval eval_zero eval_add eval_neg eval_sub eval_const_mul eval_mul_const
  eval_div_const eval_abs eval_max eval_mono eval_nonneg eval_congr eval_tendsto_iff eval_eq_zero_iff mk
  U weight nonneg)
end Scale

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
