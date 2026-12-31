module

public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
public import OAI.NumberTheory.Langlands.AutCore
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Specification against the spectral convention
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SpectralConvention

open _root_.MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "X" => AutoSpace n F
local notation "μ" => spaceMeasure n F

/-- Vanishing constant terms for the maximal proper standard parabolics,
à la `IsCuspidal` but for Haar-a.e. translate. -/
def CuspidalAE (f : G → ℂ) : Prop :=
  ∀ (a b : ℕ) (h : a + b = n), 0 < a → 0 < b →
    ∀ᵐ g ∂adelHaar n F,
      ∫ u : (Blocks.bin a b h).unipotent (Adele F),
        f ((u : G) * g) ∂(Blocks.bin a b h).unipotentDHaar F = 0

/-- Embedding in cuspidal L² of the automorphic quotient modulo positive split
center (right regular representation). -/
def Embedding (π : HilbRep G) (T : π →ₗᵢ[ℂ] Lp ℂ 2 μ) : Prop :=
  (∀ g v, T (π.ρ g v) =ᵐ[μ] fun x => T v (g⁻¹ • x)) ∧
    ∀ v, CuspidalAE (T v ∘ toAuto)

def Occurs (π : HilbRep G) : Prop :=
  ∃ T, Embedding π T

variable (n F)

/-- Dictionary with the spectral convention:

* For any irreducible unitary representation τ,
  UCusp membership ↔ τ occurs in cuspidal L² up to unitary norm twist.
* In the centered case (split center acts trivially), this is
  equivalent to occurrence *without* twisting.
* Every embedding has continuous cuspidal representatives on smooth vectors.
* Integrability and well-definedness sides of UCusp and Occurs.
-/
structure Specification : Prop where
  all_iff (τ : HilbDual G) :
    (∃ π : UCusp F n, π.base = τ) ↔
      ∃ t : ℝ, Occurs (τ.rep.twist
        ((HeckeChar.normPow F (Complex.I * t)).comp (classDet n F)))
  centered_iff (τ : HilbDual G) :
    (∃ π : UCusp F n, π.Centered ∧ π.base = τ) ↔ Occurs τ.rep
  smooth (π : HilbRep G) (T : π →ₗᵢ[ℂ] Lp ℂ 2 μ) (h : Embedding π T)
    (v : π.ASmooth) :
    ∃ f : X → ℂ, Continuous f ∧ T (π.aVal v) =ᵐ[μ] f ∧
      IsCuspidal (f ∘ toAuto) ∧
      ∀ g, l2Corr (f ∘ toAuto) g = ⟪π.aVal v, π.ρ g (π.aVal v)⟫_ℂ
  period_ae (v : Lp ℂ 2 μ) (f : X → ℂ) (hf : Measurable f) (he : v =ᵐ[μ] f) :
    (CuspidalAE (f ∘ toAuto) ↔ CuspidalAE (v ∘ toAuto)) ∧
    ∀ (a b) (h : a + b = n), ∀ᵐ g ∂adelHaar n F,
      Integrable (fun u : (Blocks.bin a b h).unipotent (Adele F) =>
        f (toAuto (u.val * g))) ((Blocks.bin a b h).unipotentDHaar F)
  period (f : G → ℂ) (hf : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (a b) (h : a + b = n) (g) :
    Integrable (fun u : (Blocks.bin a b h).unipotent (Adele F) =>
      f (u.val * g)) ((Blocks.bin a b h).unipotentDHaar F)
  corr (f : G → ℂ) (hf : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hs : ∀ t g, ‖f (split n F t * g)‖ = ‖f g‖)
    (hm : MemLp f 2 (autoMeasure n F)) (g : G) :
    Integrable (fun x => conj (f x) * f (x * g)) (autoMeasure n F)

end OAI.NumberTheory.Langlands.SpectralConvention
