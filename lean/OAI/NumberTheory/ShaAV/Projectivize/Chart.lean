module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Irreducible

/-!
# One-chart data on a complete algebraic group

An intermediate representation in the passage from schemes to projective
coordinates on geometric points.
-/

public section

namespace SAV.Projectivize

open Set MvPolynomial

/-- Affine-chart information. The topology should be the Zariski topology
on points. We need the chart on its translates too, with the same coordinates
(pulled back). -/
structure Chart (G : Type) [AddCommGroup G] [TopologicalSpace G] where
  irred : IrreducibleSpace G
  continuous_sub_left : ∀ a : G, Continuous (fun x => a - x)
  U : Set G
  isOpen : IsOpen U
  nonempty : U.Nonempty
  ι : Type
  [finite : Finite ι]
  /-- Chart coordinates (junk outside their domain). -/
  c : G → ι → ℂ
  inj : InjOn c U
  open_poly : ∀ p : MvPolynomial ι ℂ, IsOpen {x | x ∈ U ∧ eval (c x) p ≠ 0}
  /-- Translated subtraction is regular. -/
  sub_local : ∀ x y a : G, x ∈ U → y ∈ U → x - y + a ∈ U → ∀ i : ι,
    ∃ p q : MvPolynomial (ι ⊕ ι) ℂ, eval (Sum.elim (c x) (c y)) q ≠ 0 ∧
      ∀ u ∈ U, ∀ v ∈ U, u - v + a ∈ U →
      eval (Sum.elim (c u) (c v)) q ≠ 0 →
        eval (Sum.elim (c u) (c v)) q * c (u - v + a) i =
          eval (Sum.elim (c u) (c v)) p
  /-- Projection from product with affine space is closed. The hypothesis
  says that the slice of the relation `S` over each translate of `U` is
  relatively closed w.r.t. chart and affine coordinates. -/
  projection : ∀ (J : Type) [Finite J] (S : G → (J → ℂ) → Prop),
    (∀ (a : G) (x) (_ : x ∈ U) (y), ¬ S (x + a) y →
      ∃ p : MvPolynomial (ι ⊕ J) ℂ, eval (Sum.elim (c x) y) p ≠ 0 ∧
        ∀ u ∈ U, ∀ v, S (u + a) v → eval (Sum.elim (c u) v) p = 0) →
    ∀ y, (∀ x, ¬ S x y) →
      ∃ p : MvPolynomial J ℂ, eval y p ≠ 0 ∧ ∀ x v, S x v → eval v p = 0

attribute [instance] Chart.finite

/-- Compatibility of chart data with a field automorphism. -/
structure Chart.Compatible {G : Type} [AddCommGroup G] [TopologicalSpace G] (C : Chart G)
    (σ : ℂ ≃+* ℂ) (f : G → G) : Prop where
  mem (x) : f x ∈ C.U ↔ x ∈ C.U
  coord (x) : x ∈ C.U → C.c (f x) = σ ∘ C.c x

end SAV.Projectivize
