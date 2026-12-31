module

public import OAI.NumberTheory.Langlands.MGL.ThetaAPI
public import OAI.NumberTheory.Langlands.MGL.WhittakerCoeff
public import OAI.NumberTheory.Langlands.AutDefs

/-!
# Statement of the global mirabolic expansion

P6. The analytic growth estimates for theta series
are in `ThetaAPI`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Classical

namespace OAI.NumberTheory.Langlands.MGL

open GroupTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

local notation "G" n:max => MGL n (Adele F)
local notation "Ψ" => AddCharacter (Adele F)

/-- Interface theorem: global Whittaker coefficients and mirabolic expansion. -/
class HaveMirabolic : Prop where
  coeff_integrable {n : ℕ} (ψ : Ψ) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (g : G n) :
    Integrable (fun u => f (u.val * g) * (ψ.whit u)⁻¹) (unipDHaar n F)
  coeff_add {n : ℕ} (ψ : Ψ) {f f' : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hc' : Continuous f') (hr' : ∀ γ g, f' (rat γ * g) = f' g) :
    whittakerCoeff ψ (f + f') = whittakerCoeff ψ f + whittakerCoeff ψ f'

  coeff_continuous_family {n : ℕ} (ψ : Ψ)
    {X : Type} [TopologicalSpace X] {f : X → G n → ℂ}
    (hc : Continuous (Function.uncurry f)) (hr : ∀ x γ g, f x (rat γ * g) = f x g) :
    Continuous (Function.uncurry fun x => whittakerCoeff ψ (f x))
  coeff_continuous {n : ℕ} (ψ : Ψ) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) :
    Continuous (whittakerCoeff ψ f)
  coeff_whittaker {n : ℕ} {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) :
    ψ.IsWhittaker (whittakerCoeff ψ f)
  coeff_tilde {n : ℕ} {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) :
    whittakerCoeff ψ⁻¹ (fun g => f (contragredient g)) = RS.tilde (whittakerCoeff ψ f)
  cusp_contra {n : ℕ} {f : G n → ℂ} (hc : Continuous f)
    (hr : ∀ γ g, f (rat γ * g) = f g) (hu : IsCuspidal f) :
    IsCuspidal (fun g => f (contragredient g))

  mirabolicW_continuous {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {W : G n → ℂ}
    (hW : IsGoodWhittaker ψ W) :
    Continuous (mirabolicW W)
  mirabolicW_summable {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {W : G n → ℂ}
    (hW : IsGoodWhittaker ψ W) (g : G n) :
    Summable (fun γ : MGL n F ⧸ unip n F =>
      if leftOut γ ∈ mirab n F then W (rat (leftOut γ) * g) else 0)
  mirabolicW_coeff {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {W : G n → ℂ}
    (hW : IsGoodWhittaker ψ W) :
    whittakerCoeff ψ (mirabolicW W) = W

  expansion {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hu : IsCuspidal f)
    (hW : IsGoodWhittaker ψ (whittakerCoeff ψ f)) :
    mirabolicW (whittakerCoeff ψ f) = f
  expansion_theta {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hu : IsCuspidal f)
    (hW : IsGoodWhittaker ψ (whittakerCoeff ψ f)) {Φ} (hΦ : Adele.Rapid Φ) (g : G n) :
    theta (whittakerCoeff ψ f) Φ g =
      f g * ∑' ξ : {ξ : Fin n → F // ξ ≠ 0}, Φ ((algebraMap F _ ∘ ξ.val) ᵥ* g.val)
  expansion_adj {m : ℕ} (hm : 0 < m) {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G (m+1) → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hu : IsCuspidal f)
    (hW : IsGoodWhittaker ψ (whittakerCoeff ψ f)) (g : G m) :
    nSeries (fun x => whittakerCoeff ψ f (embedUL (Nat.le_succ m) x)) g =
      f (embedUL (Nat.le_succ m) g)
  coeff_ne_zero {n : ℕ} (hn : 0 < n) {ψ : Ψ} (hψ : ψ.IsGlobal) {f : G n → ℂ}
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g) (hu : IsCuspidal f)
    (hf : f ≠ 0) : whittakerCoeff ψ f ≠ 0

end OAI.NumberTheory.Langlands.MGL
