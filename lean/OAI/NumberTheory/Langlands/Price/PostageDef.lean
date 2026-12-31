module

public import OAI.NumberTheory.Langlands.BandDef

/-!
# Local measurements for secondary bills

Postage = smoothed high-cut reading, convenient for passing to
ultralimits. Allowance = error term based solely on local primary ranks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Price

variable {C : TriCat.{0}}

def postage (P : Price C) (W : C → ℂ) (p : ℝ) (X : C) : ℂ :=
  8 * P.bandHigh W p (p + 1/8) X

def allowance (P : Price C) (k p : ℝ) (Y : C) : ℝ :=
  256 * (k+1) * (P.r p Y + P.r (p-1/2) Y)

end OAI.NumberTheory.Langlands.Price
