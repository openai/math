module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint

/-!
# One-sided closure of bare wage redemption
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false
open PIT Sleeve Supply Cube Filter
open scoped Ac Topology

/-- Redemption is closed under a limit of good recipes. It suffices to have
a *one*-sided comparison of actual kernels with the candidate, and convergence
of mask-wise fees. Pass each packed test separately. -/
class EnvelopeLaw : Prop where
  redeem {I : Type} {M : Machine I} [Serre.Available.{0}]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {s : Station I} [s.U.CI] {p : Lamps M}
    {wide : Qty → Prop} {r : Recipe s.U p Z} {fee : Qty → Z → ℝ}
    {J : Type} {l : Filter J} [l.NeBot]
    {r' : J → Recipe s.U p Z} {fee' : J → Qty → Z → ℝ}
    {y : Qty} {b : ℚ} {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M}
    {f : ∀ j, StepOp (Y j) P}
    (g : r.Good s wide fee)
    (ok : ∀ᶠ j in l, (r' j).Good s wide (fee' j))
    (t : ∀ x, wide x → ∀ z, Tendsto (fun j => fee' j x z) l (𝓝 (fee x z)))
    (k : ∀ x, wide x → ∀ {a d m c}, Swell M s x a d m c →
      ∀ᶠ j in l, ∀ z, r.k x a z ≤ (r' j).k x a z)
    (h : 0 ≤ y)
    (redeem : ∀ᶠ j in l, Redeems s ((r' j).wage wide) y b f) :
    Redeems s (r.wage wide) y b f

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
