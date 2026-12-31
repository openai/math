module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
public import OAI.NumberTheory.Langlands.FRep.Data
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Transfer from parameter agreement to fss WD and Euler agreement
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

/-- Local dictionary consequences. -/
structure FiniteCert {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (ι : QpBar p ≃+* ℂ) (v : FinPlace F) (D : WD (QpBar p) (LocalWeil v.Comp))
    (A : Param (LocalWeil v.Comp × SU2)) : Prop where
  wd_iff (B) : (D.fss.map ι.toRingHom).cl = B.wd ↔ A = B
  roots : D.eulerRoots.map ι = A.eulerRoots
  artin : D.artin = A.artin

class FiniteTransfer : Prop where
  cert : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {v : FinPlace F} {D : WD (QpBar p) (LocalWeil v.Comp)}
    {A : Param (LocalWeil v.Comp × SU2)},
    (D.map ι.toRingHom).toParam = A → FiniteCert ι v D A

variable [FiniteTransfer] [LocalWDData]
open _root_.NumberField GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  [PeriodRings] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {P : Param (ZF K e)} {w : ℤ}

theorem finiteCert [FinMatch K] (hg : X.Geometric) (hw : X.HasWeight ι w) (v : FinPlace F) :
    FiniteCert ι v (X.wd v) ((aut K e ι X).locFin v) :=
  FiniteTransfer.cert (FinMatch.toParam e hg hw v)

end OAI.NumberTheory.Langlands.GaloisReciprocity
