module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.SecantLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants

/-!
# Tower products and secants from separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open WireSys Filter Topology

variable {B : Base} (T : Tower B)

/-- Time coordinate. -/
def sepTime (z : T.Z) : ℝ := z.1.toAdd

theorem sepClock : RightAct.Clock T.sepTime :=
  ⟨fun _ _ => rfl, fun r => ⟨(.ofAdd r, 1), rfl⟩⟩

variable [B.R.NeutralTensor] [T.unary.Attained]

theorem product_valid_of_separates [RankQuotients.{0}] [T.unary.Independent]
    (h : T.D.action.Separates T.sepTime) :
    T.product.Valid :=
  h.products_valid T.sepClock

theorem secantLaws_of_separates [T.product.Valid]
    (h : T.D.action.Separates T.sepTime) :
    T.SecantLaws where
  existsUnique_secant {I J} _ {U S z} hz Q := by
    have := Q.attained
    exact T.product.extend (h.secant (z := z) hz Q)
  existsUnique_multiSecant {I J K} _ _ {U S f z} hz Q := by
    have := Q.attained
    exact T.product.extend (h.multiSecant T.sepClock T.product.law f (z := z) hz Q)
  tendsto_rk {I J} _ {l z} hz _ p s := by
    have e : T.D.action.price s p = rk (s.inf fun j => T.axis j (p j)) :=
      (T.D.action.price_glb s p).unique (T.product.rank_law s p)
    rw [← e]
    exact h.tendsto s p hz

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
