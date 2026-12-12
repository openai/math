module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Adelic slope formalism

Definitions for the foliation/slope argument toward A.
Here "adelic" is entirely nonarchimedean, real valued. In application
the field and its absolute values will come from a limit.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- A field with an integral product formula, given by absolute values parameterized
by a measure space. All local absolute values are nonarchimedean. We assume countability
of the field or completeness of the sigma-algebra in the strong sense that *every*
set is measurable, as a convenient sufficient condition for measurability results.
-/
structure GloballyValuedField (K : Type) [Field K] (V : Type) [MeasurableSpace V] where
  μ : Measure V
  abs : V → AbsoluteValue K ℝ
  nonarch (v) : IsNonarchimedean (abs v)
  integrable (x : K) : Integrable (fun v => Real.log (abs v x)) μ
  prod_eq (x : K) : ∫ v, Real.log (abs v x) ∂μ = 0
  small : Countable K ∨ ∀ s : Set V, MeasurableSet s

variable {K : Type} [Field K]

/-- Ultrametric seminorm. -/
structure UltrametricSeminorm (v : AbsoluteValue K ℝ) (E : Type) [AddCommGroup E] [Module K E] where
  toFun : E → ℝ
  nonneg' (x) : 0 ≤ toFun x
  add_le' (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
  smul' (a : K) (x) : toFun (a • x) = v a * toFun x

namespace UltrametricSeminorm

variable {v : AbsoluteValue K ℝ} {E : Type} [AddCommGroup E] [Module K E]

instance : FunLike (UltrametricSeminorm v E) E ℝ where
  coe := toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ h; cases h; rfl

@[ext]
lemma ext (p q : UltrametricSeminorm v E) (h : ∀ x, p x = q x) : p = q := DFunLike.ext p q h

lemma nonneg (p : UltrametricSeminorm v E) (x) : 0 ≤ p x := p.nonneg' x

lemma add_le (p : UltrametricSeminorm v E) (x y) : p (x+y) ≤ max (p x) (p y) := p.add_le' ..

lemma smul (p : UltrametricSeminorm v E) (a : K) (x) : p (a • x) = v a * p x := p.smul' ..

@[simp]
lemma zero (p : UltrametricSeminorm v E) : p 0 = 0 := by simpa using p.smul 0 0

def comp {F : Type} [AddCommGroup F] [Module K F] (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) : UltrametricSeminorm v F where
  toFun x := p (f x)
  nonneg' _ := p.nonneg _
  add_le' _ _ := by rw [map_add]; apply p.add_le
  smul' _ _ := by rw [map_smul]; apply p.smul

/-- Determinant seminorm, on a top wedge of vectors.
For a basis `x`, the infimum is over all wedge presentations.
The `0`-dimensional determinant of the empty tuple has norm `1`.
Only intended with finite-dimensional `E`, index set of cardinality `finrank K E`. -/
def det {ι : Type} [Fintype ι] (p : UltrametricSeminorm v E) (x : ι → E) : ℝ := by
  classical
  exact ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i)

/-- Nondegeneracy, i.e. being bounded below by positive multiples of linear forms. -/
def Nondegenerate (p : UltrametricSeminorm v E) : Prop :=
  ∀ f : E →ₗ[K] K, ∃ C : ℝ, ∀ x, v (f x) ≤ C * p x

end UltrametricSeminorm

variable {V : Type} [MeasurableSpace V]

/-- A family of local seminorms. -/
def AdelicMetric (G : GloballyValuedField K V) (E : Type) [AddCommGroup E] [Module K E] :=
  ∀ v : V, UltrametricSeminorm (G.abs v) E

namespace AdelicMetric

variable {G : GloballyValuedField K V} {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]

-- No FunLike; application works by unfolding.

example (m : AdelicMetric G E) (v : V) (x : E) : ℝ := m v x

/-- Adelic admissibility for metrics on finite-dimensional spaces.
Says the seminorm is measurable and bounded adelically with bounded inverse. -/
structure Good (m : AdelicMetric G E) : Prop where
  measurable (x : E) : AEMeasurable (fun v => m v x) G.μ
  bounded (x : E) : ∃ g : V → ℝ, Integrable g G.μ ∧ ∀ᵐ v ∂G.μ, m v x ≤ Real.exp (g v)
  lower (f : E →ₗ[K] K) : ∃ g : V → ℝ, Integrable g G.μ ∧
    ∀ᵐ v ∂G.μ, ∀ x, G.abs v (f x) ≤ Real.exp (g v) * m v x

def comp (m : AdelicMetric G E) (f : F →ₗ[K] E) : AdelicMetric G F := fun v => (m v).comp f

def sub (m : AdelicMetric G E) (S : Submodule K E) : AdelicMetric G S := m.comp S.subtype

variable [FiniteDimensional K E]

/-- Adelic degree: minus log volume-cost of a basis. -/
def deg (m : AdelicMetric G E) : ℝ :=
  - ∫ v, Real.log ((m v).det (finBasis K E)) ∂G.μ

/-- Upper bound for all subspace slopes. -/
def MaxLE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, (m.sub S).deg ≤ r * finrank K S

/-- Lower bound for all quotient slopes. -/
def MinGE (m : AdelicMetric G E) (r : ℝ) : Prop :=
  ∀ S : Submodule K E, r * ((finrank K E : ℝ) - finrank K S) ≤ m.deg - (m.sub S).deg

end AdelicMetric
end OAI.NumberTheory.Vojta.Geometry
