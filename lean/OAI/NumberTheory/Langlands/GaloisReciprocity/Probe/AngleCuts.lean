module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages

/-!
# Angle comparison stages
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime]

class SplitAngles : Prop where
  angles {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X : FRep (QpBar ℓ) (AbsGal F)} :
    ImagSplit F ℓ → Cool ι X → Angles ι X (aut K e ι X) 0

class AllAngles : Prop where
  angles {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {w : ℤ}
    {X : FRep (QpBar ℓ) (AbsGal F)} :
    X.Geometric → X.HasWeight ι w → Angles ι X (aut K e ι X) w

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
