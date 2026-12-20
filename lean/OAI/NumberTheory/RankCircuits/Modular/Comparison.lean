module

public import OAI.NumberTheory.Transcendence.Tensor.Layout
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type}

/-- Entry is dyadic, of magnitude at most 2^k and denominator dividing
2^k. -/
def Small (k : ℕ) (x : ℚ) : Prop :=
  |x| ≤ 2 ^ k ∧ ∃ a : ℤ, x * 2 ^ k = a

/-- Tensor supplied by local multipliers (one per site), dyadic with
controlled height. -/
def Pure (k : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
    ∀ x, t x = ∏ᶠ s, f s x

/-- Sum of at most 2^r pure tensors. For an output-input *kernel*, this
means summing over r broadcast bits (padding with zeros as necessary)
and using local matrices depending on the broadcast index. Equivalently,
apply local maps to copies of the input tensor in disjoint blocks at each
site (a direct sum of copies). -/
def Mixture (k r : ℕ) (L : Layout S X) (t : X → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → X → ℚ),
    Fintype.card I ≤ 2 ^ r ∧ (∀ i, Pure k L (z i)) ∧
      ∀ x, t x = ∑ i, z i x

/-- e belongs to `2^b ℤ + [-2⁻ᵇ,2⁻ᵇ]`. -/
def Error (b : ℕ) (e : ℚ) : Prop :=
  ∃ z : ℤ, |e - 2 ^ b * z| ≤ (2 ^ b)⁻¹

/-- Kernel application (output index first). -/
def applyK (f : X × Y → ℚ) (u : Y → ℚ) (x : X) : ℚ :=
  ∑ᶠ y, f (x,y) * u y

/-- t can be obtained approximately from u via a mixture. -/
def Approx (b k r : ℕ) (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∃ f : X × Y → ℚ, Mixture k r (L.prod M) f ∧
    ∀ x, Error b (t x - applyK f u x)

/-- Modular comparison, `t ≼ u`.

Simultaneously increase requested error bit rate and decrease broadcast bit
rate via a single parameter, cofinally; use of integer parts in the exponent
doesn't affect the relation.

On integral tensors, this is directly the comparison in the synthesis. We
define it also on rational tensors for convenience (we will prove compatibility
with rational restriction equivalence, in particular with scaling to integral
representatives).
-/
def Comparison (L : Layout S X) (t : X → ℚ)
    (M : Layout S Y) (u : Y → ℚ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    Approx (c * n) (k * n) (n / c) (L.pow n) (tpow t n) (M.pow n) (tpow u n)

end OAI.NumberTheory.RankCircuits.Modular
