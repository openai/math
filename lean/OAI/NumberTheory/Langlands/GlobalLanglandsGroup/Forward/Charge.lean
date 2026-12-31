module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Solutions
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionDefs

/-! P6 ex:charge for the output of P5, uniformly in the category and charge. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open SatakeEq _root_.Filter

universe u

variable {K ι} {n : ℕ} {D : Type u}

local notation "H" => (Fin n → ZF K ι)

/-- Normalized action on functions on D (isomorphism classes of sections). -/
def translate (move : D → H → D) (g : H) (y : D → ℂ) (x : D) : ℂ :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.reading (_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.weight (fun z : ZF K ι ↦ z.1.toAdd)) move y x g

/-- Span of normalized translates of the charge. -/
def chargeSpan (move : D → H → D) (y : D → ℂ) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ (Set.range fun g ↦ translate move g y)

variable (K ι) [Stabilizers K] [HasCoeff K]

structure ChargeAt (π : UCusp F n) (move : D → H → D) (y : D → ℂ) : Prop where
  iso (w : ⋀[ℂ]^n (xRep K ι π).rep) (hw : w ≠ 0) :
    ∃ e : (xRep K ι π).rep.boxPower n ≃ₗ[ℂ] (chargeSpan move y),
      (e (epsilon _ w) : D → ℂ) = y ∧
      ∀ g v, (e (((xRep K ι π).rep.boxPower n).ρ g v) : D → ℂ) = translate move g (e v)
  dim : Module.finrank ℂ (chargeSpan move y) = n ^ n
  readings (m : H → ℂ) :
    m ∈ Submodule.span ℂ (Set.range fun x g ↦ translate move g y x) ↔ Solution K ι π m
  frob :
    ∀ᶠ q in atTop, ∀ S : Set (ZF K ι),
      (∀ᶠ v in degreeOne F, ∀ f₀ ∈ frobs K ι v, ∃ f ∈ S,
        levelMap K ι q f = levelMap K ι q f₀) →
      Submodule.span ℂ ((fun g ↦ translate move g y) '' {g | ∀ i, g i ∈ S}) =
        chargeSpan move y

/-- P6 ex:charge. It suffices that motions act as a right action as tested on y. -/
def Charge : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ (π : UCusp F n), π.Centered →
    ∀ {D : Type u} (move : D → (Fin n → ZF K ι) → D) (y : D → ℂ),
      y ≠ 0 →
      (∀ x, y (move x 1) = y x) →
      (∀ x g h, y (move (move x g) h) = y (move x (g * h))) →
      _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Interpolates (motionPlacements K ι) π.satake (fun x g ↦ translate move g y x) →
      ChargeAt K ι π move y

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
