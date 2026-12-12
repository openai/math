module

public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Betti.Integral
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Integral bases in Betti cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open AlgebraicGeometry Module

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

abbrev lattice : Submodule ℤ (X.HB s ℚ i) :=
  LinearMap.range (X.castB s i ℤ ℚ)

/-- Integral basis in Betti cohomology. -/
abbrev IntegralBasis {n : Type*} (b : Basis n ℚ (X.HB s ℚ i)) : Prop :=
  OAI.NumberTheory.Transcendence.IntegralBasis (X.castB s i ℤ ℚ) b

variable {n : Type*} {b : Basis n ℚ (X.HB s ℚ i)}

example (h : X.IntegralBasis s i b) : X.HB s ℤ i →ₗ[ℤ] (n → ℤ) :=
  h.coords

variable [HBFinite]

set_option backward.isDefEq.respectTransparency false in
/-- The image of integral Betti cohomology is a lattice. -/
instance : (X.lattice s i).IsLattice ℚ where
  fg := Module.Finite.iff_fg.mp inferInstance
  span_eq_top := X.span_castB s i ℤ ℚ

set_option backward.isDefEq.respectTransparency false in
lemma exists_integralBasis :
    ∃ n : ℕ, ∃ b : Basis (Fin n) ℚ (X.HB s ℚ i), X.IntegralBasis s i b :=
  exists_respectsLattice _ inferInstance

open Submodule Set

set_option backward.isDefEq.respectTransparency false in
lemma exists_integralBasis_flag {U V : Submodule ℚ (X.HB s ℚ i)} (huv : U ≤ V) :
    ∃ u f t : ℕ, ∃ b : Basis (Fin u ⊕ Fin f ⊕ Fin t) ℚ (X.HB s ℚ i),
      X.IntegralBasis s i b ∧ span ℚ (range (b ∘ Sum.inl)) = U ∧
        U ⊔ span ℚ (range (b ∘ Sum.inr ∘ Sum.inr)) = V :=
  exists_respectsLattice_flag _ inferInstance huv

end OAI.NumberTheory.Transcendence.Cell
