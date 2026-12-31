module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
public import OAI.NumberTheory.Langlands.SatakeEq.Motion

/-! P6 ex:main. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open Langlands

open _root_.Filter

variable [Stabilizers K] [HasPicard K] [HasCoeff K]

/-- Conclusions at one unitary cuspidal representation (in positive rank).

Matching at places is stated on full placements. The representation also
lives on every sufficiently high level (kernel containment); hence matching
holds for arbitrary lifts of placements there too. -/
structure MainAt {n : ℕ} (π : UCusp F n) : Prop where
  simple : (xRep K ι π).Simple
  dim : (xRep K ι π).dim = n
  satake : ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, (xRep K ι π).roots f = π.satake v
  level : ∀ᶠ q in atTop, ∀ z, SatakeEq.levelMap K ι q z = 1 → (xRep K ι π).ρ z = 1
  unique (Y : URep.Class (ZF K ι))
    (h : ∀ᶠ v in degreeOne F, ∀ f ∈ frobs K ι v, Y.roots f = π.satake v) :
    Y = xRep K ι π
  det (z) : (xRep K ι π).det z = π.central (picard K ι z)
  dual : xRep K ι π.dual = (xRep K ι π).dual
  twist (χ : HeckeChar F) (hχ : χ.IsUnitary) : xRep K ι (π.twist χ hχ) =
    xRep K ι π * URep.Class.lineUnit (χ.comp (picard K ι)) (fun _ ↦ hχ _)
  centered (h : π.Centered) (t) : (xRep K ι π).ρ (t, 1) = 1

/-- P6 ex:main and reformulations WeakCorr and TwistCorr. -/
structure Result : Prop where
  weakCorr : WeakCorr K
  twistCorr : TwistCorr K
  main {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ} [NeZero n] (π : UCusp F n) : MainAt K ι π

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
