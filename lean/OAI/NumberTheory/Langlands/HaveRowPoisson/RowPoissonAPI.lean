module

public import OAI.NumberTheory.Langlands.GlobalCharacter
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.Adele.Rapid
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.MGL.Split

/-!
# Poisson formula for rows, after adelic change of variables
-/

public section

namespace OAI.NumberTheory.Langlands

open Matrix MGL

variable (F : Type) [Field F] [NumberField F]

class HaveRowPoisson : Prop where
  rapid {n : ℕ} {Φ : (v : Place F) → (Fin n → v.Comp) → ℂ}
    (h : IsPureSB Φ) : Adele.Rapid (Adele.tensor Φ)
  fourier {n : ℕ} {Φ : (v : Place F) → (Fin n → v.Comp) → ℂ}
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal) (h : IsPureSB Φ) :
    IsPureSB (fun v => (ψ.loc v).fourierVec (Φ v))
  summable {n : ℕ} {Φ : (v : Place F) → (Fin n → v.Comp) → ℂ}
    (h : IsPureSB Φ) (g : MGL n (Adele F)) :
    Summable (fun ξ : Fin n → F => Adele.tensor Φ ((algebraMap F _ ∘ ξ) ᵥ* g.val))
  poisson {n : ℕ} {Φ : (v : Place F) → (Fin n → v.Comp) → ℂ}
    {ψ : AddCharacter (Adele F)} (hψ : ψ.IsGlobal)
    (h : IsPureSB Φ) (g : MGL n (Adele F)) :
    ∑' ξ : Fin n → F, Adele.tensor Φ ((algebraMap F _ ∘ ξ) ᵥ* g.val) =
      (detNorm g : ℂ)⁻¹ * ∑' ξ : Fin n → F,
        Adele.tensor (fun v => (ψ.loc v).fourierVec (Φ v))
          ((algebraMap F _ ∘ ξ) ᵥ* (contragredient g).val)

end OAI.NumberTheory.Langlands
