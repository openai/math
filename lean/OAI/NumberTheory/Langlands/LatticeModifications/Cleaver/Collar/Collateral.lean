module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! # Bare collateral -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Cache Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m}
open Cache.Stand
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (t : Trolley h Z) (u : h.Hull Z)

/-- Bare collateral, e.g. from Trolley.Backing. -/
structure Collateral : Prop where
  voucher : Nonempty (t.Voucher u)
  funds (s a b) : t.HotX s a → t.HotY b →
    ∃ μ, Assembly t.Ω (t.recipe.k (t.label s a b) (t.joint s a b)) μ
      (due x U m t.recipe t.Ω (t.label s a b) (t.joint s a b)).cash

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
