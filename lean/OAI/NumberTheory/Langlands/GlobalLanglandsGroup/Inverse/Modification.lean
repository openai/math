module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerVertical

/-!
# Modifications of completed L-functions

Paper 6, both editions, `inv:modified` and hypotheses of `inv:pole`.

At finite places, specifying the multiset of roots is equivalent to
specifying the polynomial with constant term 1 (once zero roots are
excluded; we permit redundant zero roots too). `EulerData` records the
entire change: new local factors and new conductor, itself any positive
real number subject to an inequality. Archimedean data are kept fixed.

The analytic conditions are phrased for the completion `completed`,
which differs from the convention in `inv:modified` by an everywhere
constant factor; in particular this doesn't affect poles or absolute-value
reflection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F]

/-- The completion has a pole. -/
def HasPole (E : EulerData F) : Prop :=
  ∃ s, E.completed.ord s < 0

/-- `D` is the original data and `E` the modified data; `B` packages three
finiteness bounds (for a family, to hold uniformly). As we only need
reflection in case of no poles, the hypothesis is stated just then. -/
structure IsModification (S : Finset (FinPlace F)) (B : ℕ) (D E : EulerData F) : Prop where
  arch : E.arch = D.arch
  outside (v) (hv : v ∉ S) : E.roots v = D.roots v
  degree (v) (hv : v ∈ S) : (E.roots v).card ≤ B
  roots (v) (hv : v ∈ S) (α : ℂ) (ha : α ∈ E.roots v) : ‖α‖ ≤ B
  ratio : E.conductor / D.conductor ≤ B
  continuation : E.HasContinuation
  reflect (h : ¬ HasPole E) (s) : ‖E.completed s‖ = ‖E.completed (1 - conj s)‖
  vertical (h : ¬ HasPole E) : Mer.IsVerticalPoly E.L

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
