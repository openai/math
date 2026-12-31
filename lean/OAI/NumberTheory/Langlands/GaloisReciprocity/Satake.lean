module

public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Satake matching

Almost-everywhere criterion using geometric Frobenius. Uses
chosen Frobenii, harmless when both sides are unramified.
No twists: raw eigenvalues on both sides.
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime]

/-- Matching geometric Frobenius polynomials (in root form). -/
def Satake (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite, P.gFrobRoots v = (X.gFrobRoots v).map ι

variable (K e)

open Classical in
/-- Global parameter match (default zero). -/
def aut (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) : Param (ZF K e) :=
  if h : ∃ P : Param (ZF K e), Satake ι X P then h.choose else 0

variable {K e}

lemma satake_aut {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)}
    (h : ∃ P : Param (ZF K e), Satake ι X P) :
    Satake ι X (aut K e ι X) := by
  rw [aut,dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.GaloisReciprocity
