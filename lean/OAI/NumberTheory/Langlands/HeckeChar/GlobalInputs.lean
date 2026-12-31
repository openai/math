module

public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.GlobalTateAPI
public import OAI.NumberTheory.Langlands.LocalChar.StandardAPI
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# Inputs from adelic Fourier analysis and Haar theory
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.MeasureTheory Filter

variable {F : Type} [Field F] [NumberField F]

abbrev TestFamily (F : Type) [Field F] [NumberField F] :=
  (v : Place F) → v.Comp → ℂ

@[expose] def TestFamily.transform (f : TestFamily F) : TestFamily F :=
  fun v ↦ (stdCharacter v.Comp).fourier (f v)

structure PoissonPair (f g : Adele F → ℂ) : Prop where
  summable_left (x : Idele F) :
    Summable (fun a : F ↦ f (algebraMap F _ a * x))
  summable_right (x : Idele F) :
    Summable (fun a : F ↦ g (algebraMap F _ a * x))
  eqn (x : Idele F) :
    (∑' a : F, f (algebraMap F _ a * x)) =
      (Idele.modulus F x : ℝ)⁻¹ * ∑' a : F, g (algebraMap F _ a * (x⁻¹ : Idele F))

class GlobalInputs (F : Type) [Field F] [NumberField F] : Prop where
  nontrivial (v : Place F) : stdCharacter v.Comp ≠ 1
  eventually_conductor :
    ∀ᶠ v : FinPlace F in cofinite, (stdCharacter v.Comp).conductor = 0
  discriminant : |(NumberField.discr F : ℝ)| =
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (stdCharacter v.Comp).conductor
  transform {f : TestFamily F} (hf : IsPureScalarSB f) : IsPureScalarSB f.transform
  poisson {f : TestFamily F} (hf : IsPureScalarSB f) :
    PoissonPair (Adele.tensorScalar f) (Adele.tensorScalar f.transform)

structure IsTensorMeasure (μ : Measure (Idele F)) : Prop where
  isHaar : μ.IsHaarMeasure
  integral (f : (v : Place F) → v.Compˣ → ℂ)
    (hf : ∀ v, Integrable (f v) (mulHaar _))
    (h1 : ∀ᶠ v in cofinite, ∀ x ∈ v.ringUnits, f v x = 1)
    (hm : Multipliable (fun v ↦ ∫ x, ‖f v x‖ ∂mulHaar _)) :
    Integrable (fun x : Idele F ↦ ∏' v, f v (x v)) μ ∧
      HasProd (fun v ↦ ∫ x, f v x ∂mulHaar _) (∫ x, ∏' v, f v (x v) ∂μ)

end OAI.NumberTheory.Langlands.HeckeChar
