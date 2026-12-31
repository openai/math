module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Garland

/-!
# Invoices at the pie counter

Temperatures (hence prices) are in units of the coupon temperature scale
`u`, except in the hypotheses asking for connections to physical
trajectories.

A command proposes a song and a tax rate, for a given dose (number
of units). Its design (salary, and pairing for tiaras) specifies the
exposures per unit.

An invoice returns a song and prices for the marks. Use at bid multiplier
`t` charges (per unit):

* mark prices, with given exposures;
* tax at `t` times the tax rate, paid on the drop in score, signed;
* for tiaras, normal fees.

For a matching song at `t=1` we can use this as an exact price; in
general only as lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks

open Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} (M : Marks a)

structure Ranking (b : ℕ) where
  score : M.Song b → ℝ
  injective : Function.Injective score
  strict : StrictMono score

structure Command (b : ℕ) where
  dose : ℝ
  aim : M.Song b
  tax : ℝ

structure Invoice (b : ℕ) where
  song : M.Song b
  price : M.Atom → ℝ

variable {M} {b : ℕ}

def Invoice.cost (v : M.Invoice b) (u : ℝ) (x) := u * v.price x

/-- Price guard requires tax sufficiently large relative to mark prices. -/
def Invoice.Small (v : M.Invoice b) (K tax : ℝ) : Prop :=
  ∀ x, K * v.price x ≤ tax

set_option backward.isDefEq.respectTransparency.types false in
/-- Per-unit wage, excluding normal fees. -/
def Command.fare (c : M.Command b)
    (score : M.Song b → ℝ) (χ : M.Atom → ℝ)
    (t : ℝ) (v : M.Invoice b) : ℝ :=
  tally v.price χ + (t*c.tax) * (score c.aim - score v.song)

structure Command.Regular (c : M.Command b) (B : ℝ) : Prop where
  nonneg : 0 ≤ c.dose
  tax : c.tax ∈ Set.Icc B⁻¹ B

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks
