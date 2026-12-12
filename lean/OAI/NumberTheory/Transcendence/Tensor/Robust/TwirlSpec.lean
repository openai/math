module

public import OAI.NumberTheory.Transcendence.Tensor.Robust.Labels

/-!
# Mesh robustness for noisy targets

Here using books of triangle labels, with elementary abelian 2-group
alphabets. If a tensor `U` is close to the label tensor in Frobenius norm,
then it has a modular robustness property too.

This interface asks only for separation at small absolute ℓ¹ tolerance
and allows a scalar multiple and taking real part.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

/-- The target and its noisy version. -/
structure Noisy (b : Book) (U : b.Index → ℂ) : Prop where
  binary (i : b.I) (a : (b.lab i).A) : a + a = 0
  width : Width b.layout.supp 100
  error : 4 * ∑ x, ‖U x - b.tensor x‖ ^ 2 ≤ ∑ x, ‖b.tensor x‖ ^ 2

class NoisyPrice : Prop where
  obstruction {b : Book} {U : b.Index → ℂ} (hU : Noisy b U)
    {u v : ℕ} {g h : ℝ}
    (hg : 10000 ≤ g) (hh : g ≤ h) (hgap : 10 * u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ c : ℂ,
      ¬ ∃ Z D : (Fin n → b.Index) → ℂ,
        TP (b.layout.pow n) Z ((b.cost - g) * n) ∧
        TP (b.layout.pow n) D ((b.cost + h) * n) ∧
        (∀ x, ∃ k : ℤ, Z x = (k : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ k : ℤ, D x = (2 : ℂ)^(v*n) * k) ∧
        ∑ x, ‖((c * tpow U n x).re : ℂ) - Z x - D x‖ ≤ ((2 : ℝ)^(20*n))⁻¹

end OAI.NumberTheory.Transcendence.Tensor.Robust
