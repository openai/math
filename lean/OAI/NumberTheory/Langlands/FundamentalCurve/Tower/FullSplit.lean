module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
import OAI.NumberTheory.Langlands.Over
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Unary specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

theorem full_allSplit [T.ProductLaws] [ProductSplittingAPI] : T.unary.AllSplit := by
  let i := T.axis ()
  have hi : i.Surjective := fun _ => ProductLaws.axis_singleton ()
  exact (T.allSplit Unit).transfer (i.inv hi) (i.inv_surjective hi)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
