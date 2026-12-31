module

public import OAI.NumberTheory.Langlands.MerUnits.Order
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Logarithmic derivative of the Hadamard product: API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MerUnits
open scoped ComplexConjugate

/-- Interface to Hadamard theory of meromorphic functions of order ≤ 1. -/
class Hadamard : Prop where
  entireOrderOne {f : MerUnits} (h : f.QuotOrderOne) (hn : ∀ z, 0 ≤ f.ord z) :
    f.EntireOrderOne
  goodCount {f : MerUnits} (h : f.QuotOrderOne) : GoodCount f.ord
  hasSum_logDeriv_sub {f : MerUnits} (h : f.QuotOrderOne)
      {s t : ℂ} (hs : f s ≠ 0) (ht : f t ≠ 0) :
    HasSum (fun z : ℂ ↦ (f.ord z : ℂ) * ((s - z)⁻¹ - (t - z)⁻¹))
      (logDeriv f s - logDeriv f t)
  hasSum_logDeriv_re {f : MerUnits} (h : f.QuotOrderOne) {s : ℂ} (hs : f s ≠ 0)
      {ε : ℂˣ} (he : ∀ z : ℂ, f z = ε * conj (f (1 - conj z)))
      {B : ℝ} (hb : ∀ z : ℂ, f.ord z ≠ 0 → |z.re| ≤ B) :
    HasSum (fun z : ℂ ↦ (f.ord z : ℝ) * ((s - z)⁻¹).re) (logDeriv f s).re

namespace MerUnits.QuotOrderOne

export Hadamard (entireOrderOne goodCount hasSum_logDeriv_sub hasSum_logDeriv_re)

end MerUnits.QuotOrderOne
end OAI.NumberTheory.Langlands
