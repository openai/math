module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Reflect

/-!
# Gram kernels in the abelian model at RankDress
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Soot Dust
open scoped Ac

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
  {S : WireSys K} {M : PackOn B K} (d : Couture.RankDress S M)

/-- Applies directly to `Soot.Heard.heart` at the rank actor. -/
theorem model_gram {α : Type} [DecidableEq α] {ar : Finset α → ℕ+}
    {w : Weave d.armor.B.N α} {g : Gram w.toMill ar} {F}
    (o : Gram.Observed (w := w) g (d.armor.eye ()).eval F) :
    Gram.Observed (w := w) g d.m.wire.contract.toAF F :=
  reflect_gram _ _ _ d.console.faithful o

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
