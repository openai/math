module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.Recipe

/-!
# Successive limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {J : Type} [Finite J] (T : Tower B)

/-- For every finite recipe, its rank in the product is the successive limit of
its unary rank with inputs translated by independently chosen motions going to
negative times. Encoded simultaneously in all partial limits `f`: the argument
`s` denotes the axes where we have already taken the limits. If one or fewer
axes remain, this limit already equals the product rank. In particular, one
time can be kept fixed. -/
def Successive (J : Type) [Finite J] : Prop :=
  ∀ {X} (t : T.unary.Recipe J X), ∃ f : Set J → (J → T.Z) → ℝ,
    (∀ z, f ∅ z = rk (t.eval (fun j => T.D.action.act (z j)))) ∧
    (∀ [DecidableEq J] (s : Set J) (j : J), j ∉ s → ∀ z,
      Tendsto (fun u => f s (Function.update z j u))
        (comap (fun z : T.Z => z.1.toAdd) atBot) (𝓝 (f (insert j s) z))) ∧
    (∀ s z, sᶜ.Subsingleton → f s z = rk (t.eval T.axis))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
