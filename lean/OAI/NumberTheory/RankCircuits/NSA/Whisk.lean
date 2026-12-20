/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Whisk.Formula

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter Growth

open scoped Whisk

set_option synthInstance.maxSize 4096

example {G : Scale} (hG : ⊥ < G)
    (I : Obj.{1}) [Testable I] (a : I → ℝˢ) (b : I → G.R) (la : Legal a) (lb : Legal b)
    (h : ∀ i, 1 ≼ a i → (b i).val ≤ₐ[2] 0) :
    ∀ᶠ q in Swell, ∀ i, 1 ≼ₐ[q] a i → (b i).val ≤ₐ[q] 0 := by
  whisk
  exact h
