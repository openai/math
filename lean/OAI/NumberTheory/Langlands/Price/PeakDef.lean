module

public import OAI.NumberTheory.Langlands.Price.PolyDef
public import OAI.NumberTheory.Langlands.ScaleDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vertical prices

Analytic setting for fixed width evaluation. P4 price:pivot,
price:collapse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology Polynomial

variable {C : TriCat.{0}}

/-- Vertical drop hypothesis, in units of Y. -/
structure Drop (P : ℂ → Price C) (F : C → Polynomial ℂ)
    (D d : ℕ) (Y A : ℝ) : Prop where
  d_pos : 0 < d
  d_le : d ≤ D
  y_pos : 0 < Y
  a_nonneg : 0 ≤ A
  poly : PolyOn P uhp F D
  initial : Initial P D
  high ⦃w : ℂ⦄ : 0 < w.im → w.im ≤ Y/2 → ∀ X' k, d < k →
    ‖((F X').comp (Polynomial.C w + Polynomial.C (w.im : ℂ) * X)).coeff k‖ ≤
      A * (w.im/Y) * (P w).mass X'

/-- Zooming near 0 at positive scale t. -/
def zoom (P : ℂ → Price C) (d : ℕ) (t : ℝ) (v : ℂ) : Price C :=
  (P (t*v)).scale ((t*‖v‖)^d)⁻¹ (d * (1 - v.arg / Real.pi))

/-- Evaluation at -a, characterized by boundary limits. -/
structure ReadsBoundary (P : ℂ → Price C) (a : ℝ)
    {E : TriCat.{0}} (Q : Price E) (L : C ⥤ E) : Prop where
  exact : TriCat.Exact L
  charge (x) : Tendsto (fun y => (P ⟨-a,y⟩).Z x) (𝓝[>] 0) (𝓝 (Q.Z (L.obj x)))
  mass (x) : Tendsto (fun y => (P ⟨-a,y⟩).mass x) (𝓝[>] 0) (𝓝 (Q.mass (L.obj x)))
  r (p x) : Tendsto (fun y => (P ⟨-a,y⟩).r p x) (𝓝[>] 0) (𝓝 (Q.r p (L.obj x)))

/-- Bounds of price:collapse for a fixed width a, with phase/mass
error ε and charge error e (relative units). -/
structure FixedWidth (P : Price C) {E : TriCat.{0}} (Q : Price E)
    (L : C ⥤ E) (d : ℕ) (a ε e : ℝ) : Prop where
  high ⦃p x⦄ : P.High p x → Q.High p (L.obj x)
  low ⦃p x⦄ : P.Low p x → Q.Low (p+ε) (L.obj x)
  mass (x) : Q.mass (L.obj x) ≤ a^d * (1 + ε) * P.mass x
  charge (x) : ‖Q.Z (L.obj x) - a^d * P.Z x‖ ≤ a^d * e * P.mass x

end OAI.NumberTheory.Langlands.Price
