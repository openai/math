module

public import OAI.NumberTheory.Langlands.Tensor.Tariff
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-! # Local tariffs for a number field -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Place

open Tensor

variable {K : Type} [Field K] [NumberField K]

/-- Tariff at a positive scale. -/
def tariffAt (v : Place K) (c : ℝ) (hc : 0 < c) : Tariff K :=
  match v with
  | .finite w => .finite w.toPlace.abv w.isNonarchimedean c hc
  | .infinite w => .infinite w.embedding c hc

/-- Unit-scale tariff. -/
def tariff (v : Place K) : Tariff K := v.tariffAt 1 zero_lt_one

/-- Real-valued log of the Frobenius (sup at a finite place) norm.
Only significant on nonzero arrays. -/
def logF (v : Place K) {α} (t : α → K) : ℝ :=
  Real.log (v.tariff.vecNorm t)

end OAI.NumberTheory.Langlands.Place
