module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Main statement: P7, DF:thm:weighted

Weighted sum; support after restriction. Multiplicity in a semisimple
representation is expressed here as the dimension of Hom from a simple.
Coefficient field: algebraic closure of Qp.

Lean sample is flexible at finitely many absolute degree-one places;
thus includes e.g. exactly the good places lifting to absolute degree one,
omitting rational primes ramifying in the prescribed normal closure.
Density filter counts missing *rational primes* (any tested place above
fails). Equivalently one can count places in the little-oh condition,
since the count differs by a factor between one and the fixed field degree.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Field F'] [NumberField F] [NumberField F']
  (r : ClosureHom F F') {ι : Type} [Fintype ι]
  (X : ι → FRep (QpBar p) (AbsGal F)) (c : ι → QpBar p)

def ExtendsAt (v : FinPlace F) : Prop :=
  ∃ w : FinPlace F', w.restrict r.base = v ∧ w.q = w.p.val

/-- A sample agreeing, except at finitely many places, with the degree-one
places admitting a degree-one prolongation. -/
structure Sample (S : Set (FinPlace F)) : Prop where
  degree : ∀ v ∈ S, v.q = v.p.val
  extends_at : ∀ᶠ v in degreeOne F, v ∈ S ↔ ExtendsAt r v

def sumTrace (v : FinPlace F) : QpBar p :=
  ∑ i, c i * (X i).aFrobTrace v

def coeff (W : FRep (QpBar p) (AbsGal F')) : QpBar p :=
  ∑ i, c i * W.homDim ((X i).galRes r)

section

variable [PeriodRings]

/-- All simples in the support of the restricted weighted sum
are geometric, with algebraic coefficients. -/
def Supported : Prop :=
  ∀ W : FRep (QpBar p) (AbsGal F'), W.Simple → coeff r X c W ≠ 0 →
    W.Geometric ∧ IsAlgebraic ℚ (coeff r X c W)

/-- The weighted trace criterion and the accompanying separation estimate.
`finite` and `density` assert equivalence for height conditions with,
respectively, finitely many exceptions and density zero exceptions. -/
structure Criterion (S : Set (FinPlace F)) : Prop where
  density :
    HeightCondition (sumTrace X c) (primeDensityPlaces F ⊓ 𝓟 S) ↔ Supported r X c
  finite :
    HeightCondition (sumTrace X c) (cofinite ⊓ 𝓟 S) ↔ Supported r X c
  separation (W : FRep (QpBar p) (AbsGal F')) :
    W.Simple → coeff r X c W ≠ 0 → ¬ W.Geometric → Separation (sumTrace X c) S

end

/-- P7 DF:thm:weighted, universally quantified. -/
def WeightedTraces [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Field F'] [NumberField F] [NumberField F']
    (r : ClosureHom F F') {ι : Type} [Fintype ι]
    (X : ι → FRep (QpBar p) (AbsGal F)) (c : ι → QpBar p),
    (∀ i, (X i).IsContinuous) → (∀ i, (X i).FinitelyRamified) → (∀ i, (X i).Semisimple) →
    ∀ S, Sample r S → Criterion r X c S

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
