module

public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import Mathlib.Topology.Order.WithTop

/-!
# Reduction to residue prices — interface

P1 `tensor:reduction` at a nonarchimedean tariff, on spaces with radial
dilations. In addition to the limit definition of the residue price,
the domination inequality here also implies the one for valid scores
(see `Law.score_le_of_ring`).
-/

noncomputable section

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

variable {R K L X : Type} [CommRing R] [Field K] [Field L]

/-- A reduction ring linking K and L. -/
structure Tariff.Residue (τ : Tariff K) (f : R →+* K) (g : R →+* L) : Prop where
  surj : Function.Surjective g
  abs_le (a : R) : τ.abs (f a) ≤ 1
  zero_iff (a : R) : g a = 0 ↔ τ.abs (f a) < 1

variable [SMul ℝ X]

/-- Radial data for reduction. -/
structure Price.GapRadial [Zero X] (p : Price X K) (τ : Tariff K) : Prop where
  one_smul (x : X) : (1 : ℝ) • x = x
  zero_smul (x : X) : (0 : ℝ) • x = 0
  mul_smul {a b : ℝ} : 0 ≤ a → 0 ≤ b → ∀ x : X, (a*b) • x = a • (b • x)
  homog {a : ℝ} : 0 ≤ a → ∀ x y, p.gap τ (a • x) (a • y) = a * p.gap τ x y
  radial {a b : ℝ} : 0 ≤ a → 0 ≤ b →
    ∀ x, p.gap τ (a • x) (b • x) = |a - b| * p.gap τ 0 x

/-- Reduction of a price to the residue field. -/
structure Price.Reduction (p : Price X K) (τ : Tariff K) (f : R →+* K) (g : R →+* L)
    (q : Price X L) : Prop where
  law : q.Law .trivial
  gap_eq (x y : X) : q.gap .trivial x y = p.gap τ x y
  homogeneous : q.Homogeneous
  eval_le : ∀ {α} [Finite α] (A : Format X α) (t : α → R),
    q.eval A (g ∘ t) ≤ p.eval A (f ∘ t)
  tendsto_eval : ∀ {α} [Finite α] (A : Format X α) (t : α → R),
    Tendsto (fun r : ℝ => ↑(r⁻¹) * p.eval (A.map (r • ·)) (f ∘ t))
      (𝓝[>] 0) (𝓝 (q.eval A (g ∘ t)))

/-- API for reduction. -/
class ReductionAPI : Prop where
  exists_reduction : ∀ {R K L X} [CommRing R] [Field K] [Field L] [SMul ℝ X] [Zero X]
    {p : Price X K} {τ} {f : R →+* K} {g : R →+* L},
    p.Law τ → τ.side = 0 → p.GapRadial τ → τ.Residue f g →
    ∃ q, p.Reduction τ f g q

alias Price.Law.exists_reduction := ReductionAPI.exists_reduction

end OAI.NumberTheory.Langlands.Tensor
