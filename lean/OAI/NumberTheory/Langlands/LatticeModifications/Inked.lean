module

public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPatch.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import OAI.NumberTheory.Langlands.Lot
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Small-order lower bounds on box pressure

One chip in a native reading, at absolute depth `u • v`.
Output predicate `Vox.Inked`: the array that witnesses
a near-optimal secant. To avoid derivative conventions, use
`0 < a < b < c`, count the length gain from price `b` to price `c`,
and ask for a lower bound using the simplex for `a`. Recall that the
`quota` already includes the score multiplier.

This is aimed at single evaluations; for agreement in mean one
would need in addition, for example, universal capture of the
arrays selected at single evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup

namespace Gears

variable {Leg : Type} [Fintype Leg]
  (Q : Gears) (c : ClockData Leg) (t : c.Color) (x : Chip) (m : Micro)

/-- Apart from the tail probability units, the target density per unit
of plaque measure and slope volume. -/
def seedDensity : ℝ :=
  Q.density x m * x.speed m ^ c.totalDim *
    ∏ i, c.speed t i ^ c.dim i

lemma seedDensity_pos : 0 < Q.seedDensity c t x m :=
  mul_pos (by positivity) (Finset.prod_pos fun _ _ => pow_pos (inv_pos.mpr (Real.exp_pos _)) _)

end Gears

namespace Vox

open CategoryTheory.Langlands

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable (D : Vox R p C)
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {l : S.Scope p} {q : l.Quake} {s : Bool}

/-- Coupon witnessed by one finite list in one or several patches.
Use absolute prices `u*c`, `u*b`. -/
def Inked (Q : Gears) (x : Chip) (m : Micro) (bits : TrimBits)
    {τ : Type} [Fintype τ] (P : τ → SeedPatch q s)
    (t : S.clock.Color) (score u : ℝ) (v : S.clock.Osc → ℝ)
    (a b c ε budget : ℝ) : Prop :=
  let area := ∑ i, (P i).area
  let L := Q.seedDensity S.clock t x m
  ∃ array : Finset q.Pair,
    (∀ y ∈ array, ∃ i, y ∈ (P i).room u v) ∧
    array.card ≤ budget * (area * L) ∧
    (let pack (h : ℝ) := array.sup fun y =>
      genTail (u*c) (u*h) (D.chip x bits ((y.site s).songs t m) score)
     (1-ε) * (u * (c-b)) * (bits.quota m score * L * simplexVol v a * area)
        ≤ gap (pack c) (pack b))

end Vox

end OAI.NumberTheory.Langlands.LatticeModifications
