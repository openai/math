module

public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.Additive
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Winding coefficients for the cost estimate

The formulation only needs readings to agree by **partition**, not
labeling of outputs. They are realized by an affine-linear observation
of a representation matrix, **at inverse label**. The condition concerns
the labels in a given set only (e.g., a fiber of label projection).

The coefficient prime is denoted by `p`, the truncation exponent by `m`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open Lab EN

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Set of labels specified by a fixed projection. -/
def Coset (F K : GField) (C : Set K.G) : Prop :=
  ∃ (h : F ≤ K) (β : F.G), C = {g | GField.res h g = β}

/-- Readings on `D` at labels in `C` have same fibers as additive readings
depending affine-linearly on a representation matrix. -/
def IsReading (M : ZpMatRep p (AbsGal ℚ) ι) (m : ℕ)
    (K : GField) (C : Set K.G)
    (D E : ALab finiteKit) (r : K.G → Piece D.lab E.lab) : Prop :=
  ∃ (L : Matrix ι ι (ZMod (p^m)) →+ (D →+ E)) (a : D →+ E),
    ∀ σ : AbsGal ℚ, K.proj σ ∈ C → ∀ x y : D,
      let A := a + L (M.red m σ⁻¹)
      r (K.proj σ) x = r (K.proj σ) y ↔ A x = A y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
