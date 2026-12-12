module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec

/-!
# Probe for noisy targets

A variant of the tensor-price multiplicity probe for noisy targets, plus
a polynomial lift (needed to avoid dependence on price overhead of the
full ambient format). This is to include the sensor principle with its
stated constants and generality.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Robust

/-- Small homogeneous polynomial (given by sum of monomials). -/
def HasForm {I : Type} (p : (I → ℂ) → ℂ) (k : ℕ) (B : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (sign : J → ℤ) (idx : J → Fin k → I),
    (Fintype.card J : ℝ) ≤ (2 : ℝ)^B ∧
    (∀ j, |sign j| ≤ 1) ∧
    ∀ z, p z = ∑ j, (sign j : ℂ) * ∏ l, z (idx j l)

/-- Noisy probe finding for the sensor. -/
class NoisyProbe : Prop where
  get {I : Type} [Finite I] {b : Book}
    (P : (I → ℂ) → b.Index → ℂ) (z₀ : I → ℂ)
    {k : ℕ} {B g h : ℝ}
    (hk : 1 ≤ k) (hB : 100 ≤ B)
    (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    (hb : (Nat.card b.Index : ℝ) ≤ (2 : ℝ)^B)
    (hg : 10^5 ≤ g) (hh : g ≤ h)
    (hP : ∀ x, HasForm (fun z => P z x) k B)
    (hpaid : ∀ z, TP b.layout (P z) (b.cost + h))
    (hU : Noisy b (P z₀)) :
    ∃ (n : ℕ) (_ : 0 < n) (f : (Fin n → b.Index) → ℤ)
      (F : (Fin (k*n) → I) → ℤ),
      (∀ i, |(F i : ℝ)| ≤ (2 : ℝ) ^ ((10^8 * B * h / g) * (k*n : ℕ))) ∧
      (∀ z, splitDot F 0 z z = splitDot f 0 (P z) (P z)) ∧
      splitDot F 0 z₀ z₀ ≠ 0 ∧
      ∀ x y, Atom (TP b.layout) B (b.cost - g) x →
        Atom (TP b.layout) B (b.cost + h) y →
        PairVanishes f (g / h / 100) x y

end OAI.NumberTheory.Transcendence.Tensor.Dual
