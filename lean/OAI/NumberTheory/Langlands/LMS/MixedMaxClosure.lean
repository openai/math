module

public import OAI.NumberTheory.Langlands.MixedMaxAPI
import OAI.NumberTheory.Langlands.LMS.Height.MixedDense
import OAI.NumberTheory.Langlands.LMS.MixedMax.MixedMaxProof
import OAI.NumberTheory.Langlands.LMS.MaxClosure
import OAI.NumberTheory.Langlands.LMS.ClosedClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Closure of mixed maximal height arguments
-/

namespace OAI.NumberTheory.Langlands.LMS

universe u v

attribute [local instance] haveMax haveClosed jTheory

public theorem haveMixedMax : HaveMixedMax.{u,v} := by
  refine
   { dense := fun H => H.dense_of_generates
     general := fun k => by
       intro I G _ _ n hn L R q p s hb
       exact MixedMax.general k hn hb
     neutral := ?_ }
  intro C _ _ _ _ k I G _ _ n hn L R q hq
  exact MixedMax.general k hn ((q.budget_zero_iff hn).mpr hq)

end OAI.NumberTheory.Langlands.LMS
