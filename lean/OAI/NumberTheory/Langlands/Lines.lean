module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.ArithmeticGeometry.Langlands.LabelBalanced.Balanced
public import OAI.NumberTheory.Langlands.Param.TimeTrivial

/-!
# Matching lines

Interface for use in higher rank reciprocity: matching with prescribed balanced
labels, real signs, imaginary quadratic twists.
Also triviality of time after normalization for parameters of any rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands
open GlobalLanglandsGroup

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime]

/-- Matching line of (geometric) weight w. -/
structure LineMatch (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F))
    (P : Param (ZF K e)) (w : ℤ) : Prop where
  dim : X.dim = 1
  geometric : X.Geometric
  hasWeight : X.HasWeight ι w
  satake : Satake ι X P
  weilTrace (v : FinPlace F) : v.p.val ≠ p → WeilTrace ι X P v
  angles : Angles ι X P w
  signs : Signs ι X P w

variable {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
  {P : Param (ZF K e)} {w : ℤ}

lemma LineMatch.autImage (h : LineMatch ι X P w) : AutImage ι P :=
  ⟨X,h.geometric,h.satake⟩

lemma LineMatch.lAlg (h : LineMatch ι X P w) : P.LAlg :=
  h.angles.lAlg

lemma LineMatch.hasRadial (h : LineMatch ι X P w) : P.HasRadial w :=
  h.angles.hasRadial

variable (K)

class Lines : Prop where
  of_line : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.dim = 1 → X.Geometric → X.HasWeight ι w → LineMatch ι X (aut K e ι X) w

  of_balanced : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {k : (F →+* QpBar p) → ℤ} (w : ℤ),
    LabelBalanced k (-w) →
    ∃ X, ∃ P : Param (ZF K e), LineMatch ι X P w ∧ ∀ τ, X.ht τ = {k τ}

  imag : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ),
    ImagQuad F → ∀ w, ∃ X, ∃ P : Param (ZF K e), LineMatch ι X P w

/-- Trivial time character after normalization if the archimedean
behavior has pure radial part. -/
class TimeAPI : Prop where
  timeTrivial : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {P : Param (ZF K e)} {w : ℤ}, P.HasRadial w → (P.twist ((w:ℂ)/2)).TimeTrivial

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.Param
open GlobalLanglandsGroup GaloisReciprocity

namespace HasRadial
export TimeAPI (timeTrivial)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [TimeAPI K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {P : Param (ZF K e)}

lemma timeTrivial_zero (h : P.HasRadial 0) : P.TimeTrivial := by
  simpa using h.timeTrivial

end HasRadial
end OAI.NumberTheory.Langlands.Param
