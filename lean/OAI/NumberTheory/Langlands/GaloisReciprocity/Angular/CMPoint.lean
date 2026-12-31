module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.YKit

/-!
# Finite data for a point used in CM synthesis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open scoped ComplexConjugate

/-- Complex and residue multiplier coordinates. -/
structure Packet (N d : ℕ) where
  α : Fin d → ℂ
  β : Fin d → (Tint N)ˣ

abbrev Tone (d r : ℕ) := Fin d → Fin r → ℂ
abbrev W (N d J : ℕ) := Fin d → Fin J → Tint N

/-- Parameter bounds for geometric estimates. -/
structure Scale (L : ℝ) (N n J : ℕ) : Prop where
  bigN : Real.exp L ^ 2000 ≤ (N : ℝ)
  bign : Real.exp L ^ 2000 ≤ (n : ℝ)
  small : (J : ℝ) ≤ Real.exp L

variable {N d r J : ℕ}

namespace Packet

variable (p q : Packet N d)

/-- Bounded point. -/
structure Bounded (L : ℝ) : Prop where
  ne (l) : p.α l ≠ 0
  norm (l) : ‖p.α l‖ ≤ Real.exp L
  inv (l) : ‖(p.α l)⁻¹‖ ≤ Real.exp L

/-- Matched points, in forward order low, high. -/
def Match (L : ℝ) (n : ℕ) : Prop :=
  p.Bounded L ∧ q.Bounded L ∧
    ∀ l, ∃ g : GaussianInt, ‖(g : ℂ)‖ ≤ Real.exp L ∧
      ‖q.α l - g * p.α l‖ ≤ 1 / (n : ℝ)^2 ∧
      (q.β l : Tint N) = reduceTint N g * (p.β l : Tint N)

def A (ω : Tone d r) : Vec r :=
  fun i => ∑ l, (p.α l * ω l i).re

def B (ω : Tone d r) : Vec r :=
  fun i => ∑ l, ((p.α l)⁻¹ * conj (ω l i)).re

/-- Pointwise action by the residue multipliers. -/
def paint (w : W N d J) : W N d J :=
  fun l j => (p.β l : Tint N) * w l j

end Packet

def Tone.Bounded (ω : Tone d r) (L : ℝ) : Prop :=
  ∀ l i, ‖ω l i‖ ≤ Real.exp L

/-- An orthogonal rotation from x to y, approximately. -/
structure Rotates (n : ℕ) (U : Vec r → Vec r) (x y : Vec r) : Prop where
  orth : Orthogonal U
  approx (i) : |U x i - y i| ≤ 1 / (n : ℝ)^2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
