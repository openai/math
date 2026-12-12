module

public import OAI.NumberTheory.Transcendence.Arith.Local.Ax
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def

/-!
# Interface for Tate-period calculations

For an open subgroup of the local Galois group, ℂₚ has no periods of nonzero weight; also,
the logarithm of the cyclotomic character is not a coboundary in ℂₚ. The invariant field in
ℂₚ is described in `Local.Ax`.

For Paper 1 §G.3 we also need a global character calculation. We bypass class field theory.
The key is that continuous additive characters G_ℚ → ℚ₂ form a line: the
only mod-2 character lifting continuously to ℤ₂ and nontrivial is the one cutting out √2.

`Tate` is an assembly node.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

class Tate : Prop where
  log_not_coboundary {p : ℕ} [Fact p.Prime]
    (U : Subgroup (GQp p)) (hU : IsOpen (U : Set (GQp p))) (x : ℂ_[p])
    (hx : ∀ g ∈ U, g • x - x =
      algebraMap ℚ_[p] ℂ_[p] (Padic.log ((cyc p g : ℤ_[p]) : ℚ_[p]))) :
    False
  eq_zero_of_weight_ne_zero {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : n ≠ 0)
    (U : Subgroup (GQp p)) (hU : IsOpen (U : Set (GQp p))) (x : ℂ_[p])
    (hx : ∀ g ∈ U, g • x = (((cyc p g : ℤ_[p]) : ℚ_[p]) ^ n) • x) :
    x = 0
  chi_sq_eq_one (χ : GQ →* ℚ_[2]ˣ) (hc : Continuous χ) (σ : qbar →+* Qpbar 2)
    (x : ℂ_[2]) (hx : x ≠ 0)
    (h : ∀ g, g • x = (χ (resQ σ g) : ℚ_[2]) • x) (τ) :
    χ τ ^ 2 = 1

end OAI.NumberTheory.Transcendence.Arith.Local
