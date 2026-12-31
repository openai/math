module

public import OAI.NumberTheory.Langlands.RS.Moderate
public import OAI.NumberTheory.Langlands.MGL.Quot
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.Theta
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.Adele.Rapid
public import OAI.Analysis.Langlands.FourierDefs
public import OAI.NumberTheory.Langlands.RS.Integral

/-!
# Unfold theta against a moderate form: interface
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands

open _root_.MeasureTheory Filter Topology MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
local notation "G" => MGL n (Adele F)

/-- Integrate two functions at fixed log determinant over the automorphic quotient. -/
def fold (f φ : G → ℂ) (t : ℝ) : ℂ :=
  ∫ g, f (split n F (.ofAdd t) * centered g) *
       φ (split n F (.ofAdd t) * centered g) ∂(autoMeasure n F)

lemma fold_split_inv (f : G → ℂ) {φ : G → ℂ}
    (h : ∀ t g, φ (split n F t * g) = φ g) (t : ℝ) :
    fold f φ t =
      ∫ g, f (split n F (.ofAdd t) * centered g) * φ g ∂(autoMeasure n F) := by
  simp only [fold, centered_apply, h]

variable (F)

/-- The inverse-argument input. For the dual calculation, use the same theorem on
dual data. -/
class HaveUnfolding : Prop where
  moderate_contra {n : ℕ} {φ : MGL n (Adele F) → ℂ} :
    IsModerate φ → IsModerate (φ ∘ contragredient)
  unfold_theta {n : ℕ} (hn : 0 < n)
      {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
      {W φ : MGL n (Adele F) → ℂ} (hw : IsGoodWhittaker ψ W)
      {Φ : (Fin n → Adele F) → ℂ} (hc : Continuous Φ) (hr : Adele.Rapid Φ)
      (hφ : IsModerate φ) :
    Continuous (fold (theta W Φ) φ) ∧
    ∀ᶠ s in comap Complex.re atTop,
      LaplaceIntegrable (fold (theta W Φ) φ) s ∧
      Integrable (ieqFn W (whittakerCoeff ψ⁻¹ φ) Φ s) (unipAdelQ n F) ∧
      laplace (fold (theta W Φ) φ) s =
        ieq (unipAdelQ n F) W (whittakerCoeff ψ⁻¹ φ) Φ s

end OAI.NumberTheory.Langlands.RS
