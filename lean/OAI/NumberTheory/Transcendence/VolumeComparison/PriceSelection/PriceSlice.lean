module

public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A slice of a thermal price

Price on one tensor format and on its powers. We state just
the rules needed for torus interpolation (*p-adic Schanuel* Lemma 8.3).
See also `OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.Power` (`Meter`, full set of formats,
more rules; arithmetic price hypotheses). Here prices are in
*exponential* units, as in the thermal price library.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open Tensor

structure ModelSequence (K : Type) [NormedField K] (X : Type) where
  fee : (X → K) → ℝ
  cost (l : ℕ) : ((Fin l → X) → K) → ℝ

  t : ℝ
  t_pos : 0 < t
  c : ℝ
  c_nn : 0 ≤ c

  positive (l : ℕ) {x} (hx : x ≠ 0) : 0 < cost l x
  zero (l : ℕ) : cost l 0 = 0
  scale (l : ℕ) (a : K) (x) : cost l (a • x) = ‖a‖ ^ t * cost l x
  power (l : ℕ) (x : X → K) : cost l (tpow x l) = fee x ^ l
  batch (l : ℕ) {I : Type} [Fintype I] [Nonempty I] (f : I → (Fin l → X) → K)
      {r : ℝ} (h : ∀ i, cost l (f i) ≤ r) :
      cost l (∑ i, f i) ≤ (Fintype.card I : ℝ) ^ c * r

def ModelSequence.loss {K : Type} [NormedField K] {X : Type} [Fintype X]
    (P : ModelSequence K X) : ℝ :=
  P.t + (Fintype.card X : ℝ) * P.c

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
