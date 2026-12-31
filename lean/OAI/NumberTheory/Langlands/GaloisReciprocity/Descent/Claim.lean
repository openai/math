module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Selection

/-!
# The standalone descent implications in P8

We state the forward descent and parity reductions for fixed comparison.
The forward reduction is used in our main proof; the parity reduction
is also given in a parameter-level version there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open _root_.NumberField Filter GlobalLanglandsGroup

section

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

section

variable (X : FRep (QpBar p) (AbsGal F)) (w : ℤ)

/-- Above a rational prime unramified in the field, with every place above good. -/
def Eligible (v : FinPlace F) : Prop :=
  let v₀ := v.restrict (algebraMap ℚ F)
  v₀.UnramOf (algebraMap ℚ F) ∧ ∀ u : FinPlace F, u.restrict (algebraMap ℚ F) = v₀ → X.Good u

/-- Unramified with the required normalized Satake multiset. -/
def Matches {n : ℕ} [NeZero n] (π : UCusp F n) (v : FinPlace F) : Prop :=
  (π.loc v).Spherical ∧ π.satake v = normalizedRoots ι X w v

end

/-- Simple geometric representations over ℚ have every-good cusp matches.
For canonical period rings, as elsewhere, `HasWeight` binds the weight variable (there is exactly
one such integer and it equals minus twice the mean). -/
def Rational [PeriodRings] : Prop :=
  ∀ {X : FRep (QpBar p) (AbsGal ℚ)} {w : ℤ},
    X.Simple → X.Geometric → X.HasWeight ι w →
      ∃ (n : ℕ) (_ : NeZero n) (π : UCusp ℚ n), ∀ v, X.Good v → Matches ι X w π v

variable (F) in
/-- Forward matching hypothesis of the parity reduction, for a given field. -/
def ForwardHere [PeriodRings] : Prop :=
  ∀ {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.Simple → X.Geometric → X.HasWeight ι w →
      ∃ (n : ℕ) (_ : NeZero n) (π : UCusp F n), ∀ᶠ v in cofinite, Matches ι X w π v

/-- Rational weight zero hypothesis: existence of a geometric realization. -/
def RationalZero [PeriodRings] : Prop :=
  ∀ {n : ℕ} [NeZero n] {σ : RealCusp ℚ n}, σ.LAlg → σ.exponent = 0 →
    ∃ X, X.Geometric ∧ Reciprocal ι X σ

end

/-- Descent implication. -/
def ForwardReduction [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}, Rational ι →
    ∀ {F : Type} [Field F] [NumberField F] {X : FRep (QpBar p) (AbsGal F)}
      {w : ℤ} {n : ℕ} [NeZero n],
      X.dim = n → X.Simple → X.Geometric → X.HasWeight ι w →
        ∃ π : UCusp F n,
          (∀ v, Eligible X v → Matches ι X w π v) ∧
          (∀ᶠ v in cofinite, Matches ι X w π v) ∧
          (∀ τ : UCusp F n, (∀ᶠ v in cofinite, Matches ι X w τ v) → τ = π)

/-- Parity implication: rational weight zero existence plus forward matching
(on the target field suffices) yield unique simple realizations. -/
def InverseReduction [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}, RationalZero ι →
    ∀ {F : Type} [Field F] [NumberField F], ForwardHere F ι →
      ∀ {n : ℕ} [NeZero n] {σ : RealCusp F n}, σ.LAlg → HasRealization ι σ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
