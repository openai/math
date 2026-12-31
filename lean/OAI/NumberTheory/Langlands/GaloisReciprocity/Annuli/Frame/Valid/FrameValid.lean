module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Frame
public import OAI.NumberTheory.Langlands.FRep.LocalHT

/-!
# Geometric frame hypothesis
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.LinearAlgebra.Langlands.MatrixTape

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

open ArithmeticGeometry.Langlands

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] [PeriodRings] {d : ι → ℕ}

/-- Frame with local geometric realizations and labels in a common interval of
length `k`. In sharp mode the column/row orthogonality identity is required separately
in each label. Here the labels of cyclotomic are positive (Geo convention). -/
structure Frame.Valid (f : Frame p d (QpBar p)) (k : ℕ) (sharp : Bool) : Prop
    extends f.Basic where
  geometric :
    ∃ (τ : PEmbedding p ℚ_[p]) (b : ℤ) (X : ι → FRep (QpBar p) (AbsGal ℚ_[p])),
      (∀ i, (X i).LocalGeometric) ∧
      (∀ i, ∃ e : Module.Basis (Fin (d i)) (QpBar p) (X i),
        ∀ g, LinearMap.toMatrix e e ((X i).ρ g) = f.rho g i) ∧
      (∀ i, ∀ j ∈ (X i).localHT τ, j ∈ Set.Icc (b - k) b) ∧
      (sharp = true → ∀ j : ℤ,
        ∑ i, f.cold i * f.hot i * ((X i).localHT τ).count j = 0)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
