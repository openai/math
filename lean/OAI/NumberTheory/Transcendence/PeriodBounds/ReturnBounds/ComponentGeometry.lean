module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GeometricSheets

/-!
# Geometry of any component

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

variable {ι σ : Type} [Fintype ι] {idx : σ → ι}
variable {A : Type} [CommRing A]

/-- Adjoin just the coordinates. -/
abbrev coordAlg (E : Type) [Field E] [Algebra E A] (b : ι → A) : Subalgebra E A :=
  Algebra.adjoin E (Set.range b)

namespace Equations

variable (e : Equations idx) (E : Type) [Field E] [Algebra E A] (b : ι → A)

def divisor : coordAlg E b :=
  MvPolynomial.aeval
    (fun j => ⟨b (idx j), Algebra.subset_adjoin ⟨_, rfl⟩⟩) e.D

/-- Consequences of Face used in applications. -/
structure Facts : Prop where
  solves : e.Solves (b ∘ idx) b
  smooth : Algebra.Smooth E A
  domain : IsDomain A
  faceted :
    ∃ _ : Algebra (e.U E) A,
      IsScalarTower E (e.U E) A ∧
      (∀ j, algebraMap (e.U E) A (e.param E j) = b (idx j)) ∧
      Module.Finite (e.U E) A ∧ Algebra.Etale (e.U E) A ∧
      0 < Module.finrank (e.U E) A ∧ Module.finrank (e.U E) A ≤ e.degree
  localized : IsLocalization.Away (e.divisor E b) A
  generates (L : Type) [Field L] [Algebra E L] [Algebra A L]
      [IsScalarTower E A L] [IsFractionRing A L] :
    IntermediateField.adjoin E (Set.range (algebraMap A L ∘ b)) = ⊤
  baseChange (L : Type) [Field L] [Algebra E L] :
    e.Face L (fun i => 1 ⊗ₜ[E] b i : ι → L ⊗[E] A)
  point {L : Type} [Field L] [Algebra E L] [IsAlgClosed L]
      {x : σ → L} (hx : e.Good x) :
    ∃ f : A →ₐ[E] L, ∀ j, f (b (idx j)) = x j

end Equations

def Faces : Prop :=
  ∀ {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {e : Equations idx}
    {E : Type} [Field E] [CharZero E] {A : Type} [CommRing A] [Algebra E A] {b : ι → A},
    e.Face E b → e.Facts E b

/-- Every geometric component is defined over a number field
of degree at most the degree of the cover. -/
def DescendFace : Prop :=
  ∀ {ι σ : Type} [Fintype ι] [Fintype σ] {idx : σ → ι} {e : Equations idx}
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {A : Type} [CommRing A] [Algebra L A] {b : ι → A}, e.Face L b →
    ∃ (s : Skin L e) (f : L ⊗[s.E] s.Z.A ≃ₐ[L] A),
      Module.finrank ℚ s.E ≤ e.degree ∧ ∀ i, f (1 ⊗ₜ s.Z.b i) = b i

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
