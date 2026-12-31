module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Deterministic witness for rank motion

The core estimate is a linear constraint on the marginal increments of several
monotone submodular ranks; it will be preserved when taking gradients at product laws.
The witness is cheap when a suitable combination of those ranks stays uniformly small.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Classical

variable {I G J : Type*}

/-- A statistic of partial assignments (the event `none` is abstention). -/
abbrev Stat (I G : Type*) := (I → Option G) → ℝ

/-- Increment at one site. -/
def diff (f : Stat I G) (s : I → Option G) (i : I) (g : G) : ℝ :=
  f (Function.update s i (some g)) - f (Function.update s i none)

structure Submod (f : Stat I G) : Prop where
  init : f (fun _ => none) = 0
  nonneg : ∀ s i g, 0 ≤ diff f s i g
  anti : ∀ {s t : I → Option G}, (∀ i, s i = none ∨ s i = t i) →
    ∀ i g, diff f t i g ≤ diff f s i g

/-- Comparison cone for marginal increments. -/
def Cone [Fintype J] (p : J → ℝ) (x : ℝ) (y : J → ℝ) (z : ℝ) : Prop :=
  ∀ (c : ℝ), 0 ≤ c → ∀ w : J → ℝ, (∀ j, w j ∈ Set.Icc 0 c) →
    ((∑ j, p j * w j) + c) * x ≤ (∑ j, w j * y j) + c * z

/-- A witness at shares `p`, explaining test values `t` to accuracy `E`.
`r` is the global rank; `d` are local ranks at the main partner; `e` is
a spare partner rank with some corrections. `B` bounds the global influence. -/
structure Witness [Fintype I] [Fintype J] [AddGroup G]
    (B E : ℝ) (p : I → J → ℝ) (t : (I → G) → ℝ) where
  r : Stat I G
  d : J → Stat I G
  e : Stat I G
  sr : Submod r
  sd : ∀ j, Submod (d j)
  se : Submod e
  cap : I → ℝ
  cap_nonneg : ∀ i, 0 ≤ cap i
  total : ∑ i, cap i ≤ B
  limit : ∀ s i g, diff r s i g ≤ cap i
  compare : ∀ s i g, Cone (p i) (diff r s i g)
    (fun j => diff (d j) s i g) (diff e s i g)
  small : ∀ s, (∑ j, d j s) + 2 * e s ≤ 3 * r s + E
  invariant : ∀ j s h,
    d j (fun i => Option.map (· + if p i j = 0 then 0 else h) (s i)) = d j s
  start : ℝ
  correct : ∀ s, |t s - start - r (some ∘ s)| ≤ E

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
