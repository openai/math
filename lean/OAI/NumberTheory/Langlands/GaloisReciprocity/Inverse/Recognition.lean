module

public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Height

/-!
# Recognition criterion

`prop:recognition`, stated directly for QpBar and the unitary
isobar.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open GlobalLanglandsGroup Filter

variable {p : ℕ} [Fact p.Prime]

def Controlled (f : AbsGal ℚ → QpBar p) : Prop :=
  ∃ (d : ℕ) (E : IntermediateField ℚ (QpBar p)), FiniteDimensional ℚ E ∧
    ∃ B C : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
      (v.q : QpBar p)^d * f v.aFrob ∈ E ∧
      IsIntegral ℤ ((v.q : QpBar p)^d * f v.aFrob) ∧
      weilHeight (f v.aFrob) ≤ B * Real.log v.q ^ C

def PowerMatch (ι : QpBar p ≃+* ℂ) (T : Isobar ℚ)
    (f : AbsGal ℚ → QpBar p) : Prop :=
  ∀ᶠ v : FinPlace ℚ in cofinite, ∀ n : ℕ, 0 < n →
    ι (f (v.aFrob^n)) = ((T.satake v).map (·^n)).sum

/-- A pairing between the multisets of factors. -/
def Pairing [PeriodRings] (ι : QpBar p ≃+* ℂ) (T : Isobar ℚ)
    (X : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  ∃ m : Multiset (TotalCusp ℚ × FRep.Irr (QpBar p) (AbsGal ℚ)),
    m.map Prod.fst = T ∧ m.map Prod.snd = X.factors ∧
    ∀ z ∈ m,
      z.2.out.Geometric ∧ z.2.out.HasWeight ι 0 ∧
      IsobarMatch ι z.2.out 0 {z.1}

/-- Recognition theorem target. -/
def Recognition [PeriodRings] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (T : Isobar ℚ) (f : AbsGal ℚ → QpBar p),
    FrobeniusFunction f → PowerMatch ι T f → Controlled f →
    ∃ X : FRep (QpBar p) (AbsGal ℚ),
      X.Geometric ∧ X.Semisimple ∧ X.char = f ∧
      X.HasWeight ι 0 ∧ IsobarMatch ι X 0 T.dual ∧ Pairing ι T.dual X ∧
      ∀ Y : FRep (QpBar p) (AbsGal ℚ), Y.Semisimple → Y.char = f → Y.Iso X

variable [PeriodRings]

/-- The geometricity step in the proof. -/
def Capture : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p} (hf : FrobeniusFunction f),
    Controlled f → (translateRep hf.finite).Geometric

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
