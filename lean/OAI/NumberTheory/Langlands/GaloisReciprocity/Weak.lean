module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.ImagSplit

/-!
# Weak forward correspondence

At this stage conditions are almost-everywhere. In particular,
algebraicity of infinity types is not yet asserted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {p : ℕ} [Fact p.Prime]

variable (K e) in
/-- Geometric, with simple matches for all simple subquotients. -/
structure Liftable (ι : QpBar p ≃+* ℂ) (X : FRep (QpBar p) (AbsGal F)) : Prop where
  geometric : X.Geometric
  match_simple : ∀ {Y : FRep (QpBar p) (AbsGal F)}, Y.Simple → Y.IsSubquotient X →
    ∃ P : Param (ZF K e), P.Simple ∧ Satake ι Y P

/-- Has a geometric realization. -/
def AutImage (ι : QpBar p ≃+* ℂ) (P : Param (ZF K e)) : Prop :=
  ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ Satake ι X P

variable (K)

/-- Every geometric representation is liftable. -/
class Weak : Prop where
  all : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → Liftable K e ι X

lemma Weak.lift [Weak K] (e : ClosureHom ℚ F) (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) :
    Liftable K e ι X := Weak.all e ι h


/-- The rational weight-zero input. -/
class ForwardZero : Prop where
  exists_simple : ∀ (e : ClosureHom ℚ ℚ)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal ℚ)},
    X.Simple → X.Geometric → X.HasWeight ι 0 →
    ∃ P : Param (ZF K e), P.Simple ∧ Satake ι X P

/-- Intermediate stage: rational weight zero, and all geometric
over imaginary quadratics. -/
class WeakBase : Prop where
  all_rat : ∀ (e : ClosureHom ℚ ℚ)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal ℚ)},
    X.Geometric → X.HasWeight ι 0 → Liftable K e ι X
  all_imag : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)},
    ImagQuad F → X.Geometric → Liftable K e ι X

lemma WeakBase.rat [WeakBase K] (e : ClosureHom ℚ ℚ) {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal ℚ)} (h : X.Geometric) (hw : X.HasWeight ι 0) :
    Liftable K e ι X := WeakBase.all_rat e h hw

lemma WeakBase.imag [WeakBase K] (e : ClosureHom ℚ F) (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)} (hF : ImagQuad F) (h : X.Geometric) :
    Liftable K e ι X := WeakBase.all_imag e ι hF h

end OAI.NumberTheory.Langlands.GaloisReciprocity
