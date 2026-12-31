module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pipeline
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Step
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Weave
import OAI.NumberTheory.Langlands.Base.HaveRelay
import OAI.NumberTheory.Langlands.Base.HaveScaled
import OAI.NumberTheory.Langlands.Ribbon.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

public theorem output_of_samples : SlotResult := by
  exact @Sector.slotResult stock Base.haveRelay Base.haveScaled Arith.LimitSpecAPI.proved
    Arith.GoodModelAPI.proved Ribbon.api windowUp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
