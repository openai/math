module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Selection
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Interpret
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Simultaneous
public import OAI.NumberTheory.Langlands.GaloisReciprocity.NormalizedOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinGlobal

/-! Main conclusions (apart from applications to companions, models,
comparison, Hasse–Weil). -/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
variable (F : Type) [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

/-- Conclusions for one field. -/
structure CoreClaims : Prop where
  /-- Reciprocity (and uniqueness). -/
  reciprocity (n : ℕ) [NeZero n] : Reciprocity F ι n
  /-- Unitary normalization. -/
  normalized (n : ℕ) [NeZero n] : UnitaryNormalization F ι n
  /-- Equivalence with the normalized criterion. -/
  raw_iff (X : FRep (QpBar p) (AbsGal F)) {n : ℕ} [NeZero n] (π : UCusp F n) (w : ℤ) :
    Reciprocal ι X (raw (π, w)) ↔ IsobarMatch ι X w (Isobar.of π)
  /-- Inverse direction. -/
  inverse {n : ℕ} [NeZero n] (σ : RealCusp F n) :
    σ.LAlg → HasRealization ι σ
  /-- Factor selection. -/
  selection : ConstituentSelection F ι

  /-- Bridge from homogeneity via HT-weight. -/
  homogeneous {X : FRep (QpBar p) (AbsGal F)} {q : ℚ} :
    X.Geometric → 0 < X.dim →
    (∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X → -Y.arithWeight = q) →
    ∃ w : ℤ, q = ↑w ∧ -X.arithWeight = ↑w ∧ X.HasWeight ι w

/-- Conclusions independent of arithmetic curve model. -/
structure CoreResult : Prop where
  field (F : Type) [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) : CoreClaims F ι
  /-- Forward existence, descent and all places for homogeneous
  geometric representations; infinity angles and signs. -/
  isobar : IsobarReciprocity
  /-- Frobenius semisimplicity. -/
  fss : FrobeniusSemisimplicity

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [HasCoeff K]

/-- Conclusions about a simultaneous arithmetic model. -/
structure CoreOn : Prop where
  simultaneous {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) : Simultaneous K e ι
  ops {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) {w : ℤ} {X : FRep (QpBar p) (AbsGal F)} :
    Selection.Good ι w X → NormalizedOps K e ι w X



theorem core_assemble [HasLoc K] [ParamCorr K] [RealCuspCorr K] [LocCompatible K]
    [Corr K] [LocSM1 K] [LocPlaced K] [Retention K]
    [GeoAPI] [GeoWeightPurity] [IndGeomAPI] [IndFrobAPI] [TensorSS]
    [SatakeAPI K] [ArchAPI K] [LiftAPI K] [Weak K] [Backward K] [ArchMatch K] [FinMatch K]
    [IsobarSatake] [IsobarReciprocity] [FinInputs] [NormInputs] :
    CoreResult ∧ CoreOn K := by
  refine ⟨⟨?_, inferInstance, frobeniusSemisimplicity K⟩, ?_⟩
  · intro F _ _ p _ ι
    let e := ClosureHom.of (algebraMap ℚ F)
    have hr (n : ℕ) [NeZero n] : Reciprocity F ι n :=
      reciprocity_of_inputs K e (by
        intro X hg hs
        obtain ⟨w, hw⟩ := hg.simple_weight hs ι
        exact ⟨w, hw, neg_eq_iff_eq_neg.mpr (hg.arithWeight_eq hw hs.dim_pos)⟩)
    exact {
      reciprocity := hr
      normalized n _ := (hr n).unitaryNormalization
      raw_iff _ := reciprocal_raw_iff
      inverse _ := hasRealization K e (hr _)
      selection := constituentSelection K e
      homogeneous := homogeneous_weight ι
    }
  · exact {
      simultaneous _ _ _ _ := simultaneous
      ops e _ _ _ _ _ h := normalizedOps K e h
    }

end OAI.NumberTheory.Langlands.GaloisReciprocity
