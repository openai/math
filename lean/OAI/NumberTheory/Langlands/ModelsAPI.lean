module

public import OAI.NumberTheory.Langlands.FRep.Models
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import Mathlib.NumberTheory.NumberField.CMField

/-!
# A common field of definition: target statement

P8, thm:companions-models.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)

/-- Coefficients of good polynomials (in fact of all WD polynomials) in E. -/
structure PolynomialsOver [LocalWDData] (E : IntermediateField ℚ (AlgClosure ℚ)) : Prop where
  good (v) (h : X.Good v) (i : ℕ) :
    ∃ x ∈ E, j x = (X.charpoly v.aFrob).coeff i
  wd (v) (g) (i : ℕ) : ∃ x ∈ E, j x = ((X.wd v).r.charpoly g).coeff i

/-- Rationality and matrix models over E for X (applying also to simple constituents). -/
structure Modeled [PeriodRings] [LocalWDData] (E : IntermediateField ℚ (AlgClosure ℚ))
    [NumberField E] : Prop where
  polynomials : X.PolynomialsOver j E
  constituent {Y : FRep (QpBar p) (AbsGal F)} (s : Y.Simple) (h : Y.IsSubquotient X) :
    Y.PolynomialsOver j E
  models : Nonempty (X.ModelFamily j E)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField

/-- A common coefficient field. For any finite family X of semisimple geometric
representations there is a Galois CM number field E over which their polynomials
are defined, with integral models at every completion at a finite place of E.
At every allowed comparison these models realize the corresponding companions. -/
class CommonModelsTheorem [PeriodRings] [LocalWDData] : Prop where
  family {F : Type} [Field F] [NumberField F] {I : Type} [Finite I]
    {p : I → ℕ} [∀ i, Fact (p i).Prime] (X : ∀ i, FRep (QpBar (p i)) (AbsGal F))
    (j : ∀ i, AlgClosure ℚ →+* QpBar (p i))
    (h : ∀ i, (X i).Geometric) (s : ∀ i, (X i).Semisimple) :
    ∃ (E : IntermediateField ℚ (AlgClosure ℚ)) (_ : NumberField E),
      IsGalois ℚ E ∧ IsCMField E ∧ ∀ i, (X i).Modeled (j i) E

namespace CommonModelsTheorem

variable [PeriodRings] [LocalWDData] [CommonModelsTheorem]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

theorem single {X : FRep (QpBar p) (AbsGal F)} (j : AlgClosure ℚ →+* QpBar p)
    (h : X.Geometric) (s : X.Semisimple) :
    ∃ (E : IntermediateField ℚ (AlgClosure ℚ)) (_ : NumberField E),
      IsGalois ℚ E ∧ IsCMField E ∧ X.Modeled j E := by
  obtain ⟨E,en,eg,ec,H⟩ := family (fun _ : Unit => X) (fun _ => j) (fun _ => h) (fun _ => s)
  exact ⟨E,en,eg,ec,H ()⟩

end CommonModelsTheorem
end OAI.NumberTheory.Langlands.GaloisReciprocity
