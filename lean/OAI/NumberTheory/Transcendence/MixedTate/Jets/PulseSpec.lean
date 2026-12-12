module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Result
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes

/-! Jet-torsor formula: assembly node. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open AlgebraicGeometry Exponential.Siegel Groups
open scoped Matrix.Norms.Elementwise

/-- At arithmetic τ, the jet transferred to de Rham coordinates
by period comparison is defined over k. -/
class ThetaJet : Prop where
  equip {g : ℕ} (D : Loc g) (τ : Dom D) (h : IsArithmetic τ.val)
      {ι : Type} [Fintype ι] (y : Dom D → ι → ℂ)
      (hy : ThetaFit D τ y) (f : (ι → ℂ) → Dom D) (hf : Branch τ y f) :
      ∃ (A : AGp (Sp qbar)) (b : A.Frame (Idx g)),
        b.mark.J = C τ.val ∧
        ∃ X : HSys (Idx g), b.Model X ∧
          ∀ r, Flags.Admissible X.P (invJet f r) ∧
            IsRationalPoint qbar (Flags.act X.P (invJet f r))

end OAI.NumberTheory.Transcendence.MixedTate.Jets
