module

public import OAI.NumberTheory.Langlands.Place
public import OAI.NumberTheory.Langlands.Tensor.Power
public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.NumberTheory.Langlands.Place.Weight

/-!
# Height condition

P1 `tensor:height`, all finite sets of places allowed. The statements are
equivalent since one can add any places for free, taking a trivial
decomposition with `z = 0`, `a v = v.logF t`. Outside the infinite places
and places of non-integrality, `logF` is nonpositive, and zero outside a
finite set.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open Filter

variable {X K : Type} [Field K] [NumberField K]

/-- Height of an array (the zero convention won't matter). -/
def height {α} (t : α → K) : ℝ :=
  ∑ᶠ v : Place K, v.weight * v.logF t

/-- Lower bound on simultaneous costs of decompositions into a cheaper
array plus remainder. -/
def Price.HeightBound (H : Price X K) : Prop :=
  ∀ {α} [Finite α] (A : Format X α) (t : α → K), t ≠ 0 →
  ∀ (S : Finset (Place K)) (a : Place K → ℝ) (δ : ℝ), 0 < δ →
    (∃ᶠ n in atTop, ∀ v ∈ S,
      ∃ z, H.eval (A.pow n) z ≤
          ↑((n : ℝ) * ((H.eval A t).unbotD 0 - δ)) ∧
        v.tariff.vec (tpow t n - z) ≤ ↑((n : ℝ) * a v)) →
    ∑ v ∈ S, v.weight * (v.logF t - a v) ≤ height t

end OAI.NumberTheory.Langlands.Tensor
