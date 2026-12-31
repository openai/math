module

public import OAI.NumberTheory.Langlands.WeightMonodromy.VarietiesStatement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase

/-!
# Disc transport criterion

The arc criterion needed to reduce `cor:varieties` to the case of
number field points. We allow any Banach algebra of functions with
an element evaluating to the coordinate, but intend the Tate algebra.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

open AlgebraicGeometry.Langlands.EtaleTheory Var Topology Filter

set_option autoImplicit false

variable [Cohomology] [FiniteDimensionality] [PeriodRings]

/-- Local varieties have geometric cohomology. -/
class LocalGeometricity : Prop where
  geo {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (X : Var K) (l : ℕ) [Fact l.Prime] (i : ℕ) :
    (X.rep l i).LocalGeometric

variable [LocalWDData] {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- All arcs have constant WD near zero. -/
def Travel {R : Type} [CommRing R] (Y : Var R)
    (l : ℕ) [Fact l.Prime] (i : ℕ)
    {A : Type} [NormedCommRing A] [NormedAlgebra K A]
    (e : K → A →ₐ[K] K) : Prop :=
  ∀ g : R →+* A, ∀ᶠ t in 𝓝 0, ∀ X X',
  Y.BaseOver ((e 0).toRingHom.comp g) X →
  Y.BaseOver ((e t).toRingHom.comp g) X' →
  (X.rep l i).localWD.Iso (X'.rep l i).localWD

/-- Descent to a model with the transport property. -/
class DiscLaw : Prop where
  descend {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (X : Var K) (l : ℕ) [Fact l.Prime] (i : ℕ) :
    ∃ (R : Stage K) (Y : Var R) (_ : Y.BaseOver R.inc X)
      (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra K A) (_ : CompleteSpace A)
      (e : K → A →ₐ[K] K) (T : A),
      Continuous (e 0) ∧ (∀ᶠ t in 𝓝 0, e t T = t) ∧ Travel Y l i e

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
