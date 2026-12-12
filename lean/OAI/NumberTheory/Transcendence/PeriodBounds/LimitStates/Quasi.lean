module

public import OAI.Analysis.QuasiAdditive
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale

/-! Re-export API names for convenience. -/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

namespace Scale
export OAI.Analysis.Scale (Thin Near QuasiAdditive)
end Scale

namespace Scale.Thin
export OAI.Analysis.Scale.Thin (congr_eventually congr of_encard_bound of_encard_le const zero
  comp_left comp_right pair neg add sub near quasi mk eval)
end Scale.Thin

namespace Scale.Near
export OAI.Analysis.Scale.Near (thin_sub of_eventually of_forall refl symm trans congr_right neg
  add sub pair comp_right thin quasi)
end Scale.Near

namespace Scale.QuasiAdditive
export OAI.Analysis.Scale.QuasiAdditive (thin map_add map_sub map_neg map_near of_additive id zero
  congr_eventually congr comp neg add sub pair near_of_map inv symm)
end Scale.QuasiAdditive

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
