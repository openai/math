module

public import OAI.Analysis.RealGerm

/-! Re-export API names for convenience. -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

abbrev Ht {ι : Type*} (U : Ultrafilter ι) := OAI.Analysis.RealGerm U

export OAI.Analysis (trimLinear trim trim_const trim_add trim_neg
  trim_sub trim_const_mul trim_mul_const trim_zero trim_close trim_pos_of_eventually trim_pos_iff
  trim_lt_iff trim_le_iff trim_mono trim_nonneg trim_congr trim_eq_zero_iff trim_eq_iff trim_tendsto_iff
  trim_gap trim_bounded tendsto_trim_bounded trim_max trim_abs trim_div_const)

namespace Ht
export OAI.Analysis.RealGerm (seq seq_const seq_lt seq_le toReal_ofReal)
end Ht

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
