module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Spark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique

/-! Length comparison on the chosen sector. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith

public theorem focus [HaveGroupingKit] [HaveCanSpec] : Focus := by
  intro B _ v u h e hp s hs a b A X Y
  rw [hs.unique (HaveCanSpec.good u), Place.Eval.gap, Place.Eval.gap,
      top_inf_eq, top_inf_eq, ← h.len_partOut hp, ← h.len_partOut hp ( _ ⊔ _ ),
      h.partOut_push_top, Mor.push_sup, h.canSpec, h.canSpec]

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten

