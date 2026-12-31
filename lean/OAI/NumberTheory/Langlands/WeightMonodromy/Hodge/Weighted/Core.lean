module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Arithmetic core criterion

Based row system over ℚ. The "observable" here is the row coefficient
at Frobenius, divided by a fixed algebraic scalar.

`CoreTheorem` suffices for all endpoints except the quantitative
separation estimate of DF; `FarTheorem` is used for that.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

/-- Normalized row system and choice of algebraic scaling of the observable. -/
structure Core (p : ℕ) [Fact p.Prime] where
  E : Type
  [fieldE : Field E]
  [numberE : NumberField E]
  K : Type
  [fieldK : NontriviallyNormedField K]
  [localK : LocalFld K]
  [ultra : IsUltrametricDist K]
  i : E →+* K
  dense : DenseRange i
  j : K →+* QpBar p
  iso : Isometry j
  R : Rows (AbsGal ℚ) K
  γ : E
  ne : γ ≠ 0

namespace Core

attribute [instance] fieldE numberE fieldK localK ultra

variable {p : ℕ} [Fact p.Prime] (c : Core p)

def emb : c.E →+* QpBar p := c.j.comp c.i

def obs (v : FinPlace ℚ) : QpBar p :=
  c.j (c.R.coeff v.aFrob) / c.emb c.γ

def rep : FRep (QpBar p) (AbsGal ℚ) := c.R.rep.map c.j

/-- Observable values in the chosen number field and of small height,
apart from density zero exceptions. -/
structure Small : Prop where
  height : HeightCondition c.obs (primeDensityPlaces ℚ)
  values : ∀ᶠ v in primeDensityPlaces ℚ, c.obs v ∈ Set.range c.emb

end Core

/-- Geometricity and effectivity criterion. -/
class CoreTheorem [PeriodRings] : Prop where
  geometric {p : ℕ} [Fact p.Prime] (c : Core p) :
    c.rep.FinitelyRamified → c.Small → c.rep.Geometric
  effective {p : ℕ} [Fact p.Prime] (c : Core p) :
    c.rep.FinitelyRamified → c.Small → BoundedDen c.obs (primeDensityPlaces ℚ) →
    c.rep.Effective

/-- Quantitative strengthening in the non-geometric case. -/
class FarTheorem [PeriodRings] : Prop where
  separation {p : ℕ} [Fact p.Prime] (c : Core p) :
    c.rep.FinitelyRamified → ¬ c.rep.Geometric → Separation c.obs Set.univ

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
