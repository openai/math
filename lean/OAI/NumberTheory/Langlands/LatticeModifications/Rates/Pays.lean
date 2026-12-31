module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Payments

Paper 4, local *conclusion* of the meter (or probe) constructions.
At a fixed scalar window, a simultaneous test for volume growth when
retaining an arbitrary other factor.

Suppose a list of columns is consumed (old list) or needs exposing
(new list). We claim the indicated gain in length (new modulo old),
at the given prices, as though we had successfully projected the
active side *onto a common target* (allowed a battery of unit mass).
As in the optimistic min-upper bounds for projections, old bids
only require containment, new bids require visibility. Importantly,
no such projection is included as data or required to exist.

This representation composes cleanly even for the masked version of
the construction (where the ideal projection would need controlling a
small leakage through an intersection). Our proof doesn't need
MDS transverse projection: we directly test the gain inequality in
a larger auxiliary target.

This is not about splitting integral window cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] {X : C}

/-- Spend `t` (nonpositive costs give identity). -/
def spend (t : ℝ) (S : Sb X) : Sb X :=
  (tau t X).push S

variable [Measured C]

/-- Initial profile ("thickness"). -/
def thick (S : Sb X) : ℝ :=
  (len C).profile S.obj 0

variable [SemTensor C]

/-- Payment at width `H`.

`s`: finite array of samples (for masked testing: *after* projection by the mask).

`m`: earned mass.

`l u`: lower and upper prices in local length units. If negative, clamped to zero;
if higher than window, clamped to window.

`tol`: error length per entry per unit retained thickness (all inclusive;
typically a very small fraction of `m*H`).

Left side: predicted gain new over old, priced, times earned mass.
Right side: actual gain generated (over old), plus tolerance. -/
def Pays {ι : Type*} [Fintype ι] (H : ℝ) (s : ι → Sb X)
    (m : ℝ) (l u : ι → ℝ) (tol : ℝ) : Prop :=
  ∀ (B : FB C) (r r' : ι → Sb (win H B)),
  m * gap
      (Finset.univ.sup fun i => spend (u i) (r' i))
      (Finset.univ.sup fun i => spend (l i) (r i)) ≤
    gap
      (Finset.univ.sup fun i => (s i).tensor (r' i))
      (Finset.univ.sup fun i => (s i).tensor (r i)) +
    tol * ∑ i, (thick (r i) + thick (r' i))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
