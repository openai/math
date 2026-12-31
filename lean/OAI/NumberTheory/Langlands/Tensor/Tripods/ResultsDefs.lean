module

public import OAI.NumberTheory.Langlands.Tensor.Reduction
public import OAI.NumberTheory.Langlands.Tensor.CanopyAdelic
public import OAI.NumberTheory.Langlands.MeanBasic

/-! Consolidated P1 Proposition `tensor:tripods`.

Arbitrary index set for the tripod factors. Canopy is the finite
support product; `Canopy.apartment` parametrizes each apartment as
an isometric copy of Euclidean space.
 -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tripods

open CategoryTheory.Langlands Geometry.Langlands Langlands

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


/-- Cut formulation: includes spanning trees, edges listed
in either orientation. -/
def Spans {X : Type} (s : Finset X) (e : Finset (X × X)) : Prop :=
  ∀ ⦃r : Finset X⦄, r.Nonempty → r ⊂ s →
    ∃ x ∈ r, ∃ y ∈ s, y ∉ r ∧ ((x,y) ∈ e ∨ (y,x) ∈ e)

def length {X} [PseudoMetricSpace X] (e : Finset (X × X)) : ℝ :=
  ∑ a ∈ e, dist a.1 a.2

variable {K E ι : Type}

def SumRule {X} [PseudoMetricSpace X] [Field K] (q : Price X K) : Prop :=
  ∀ ⦃s e⦄, Spans s e → ∀ ⦃w⦄, length e ≤ w →
    ∀ {α β : Type} [Finite α] [Fintype β] {F : Format X α}, F.On s →
      ∀ t : β → α → K, q.eval F (∑ i, t i) ≤ soft w (fun i => q.eval F (t i))

abbrev Sites (E ι : Type) := Canopy E ι (Fin 3)

def shift [Add E] (u : E) (x : Sites E ι) : Sites E ι := ⟨u + x.base,x.tree⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Whole-space properties of both types of price.
Gaussian widths on isometric Euclidean flats (in particular
each apartment). Also convexity along simultaneous geodesics,
base translation invariance, and the uniform spanning-tree sum bound. -/
structure Shape [Field K] (p : Price (Sites E ι) K) (τ : Tariff K) : Prop where
  law : p.GaussianLaw τ
  convex : p.JointConvex
  invariant : ∀ u, p.along (shift u) = p
  sum : SumRule p

/-- Global geometric price, with geometric restrictions
(including translation invariance) to each apartment. -/
def Geometry [Field K] (H : Price (Sites E ι) K) : Prop :=
  Shape H .trivial ∧ H.Homogeneous ∧
    ∀ {κ : Type} [Fintype κ] (e : κ ↪ ι) (l : κ → Branch.Line (Fin 3)),
      let p := H.along (Canopy.apartment e l)
      p.GaussianLaw .trivial ∧ p.Homogeneous ∧ p.EuclideanMotion

def LocalShape [NormedField K] [IsUltrametricDist K]
    (q : Price (Sites E ι) K) (τ : Tariff K) : Prop :=
  Shape q τ ∧
    ∀ {κ : Type} [Fintype κ] (e : κ ↪ ι) (l : κ → Branch.Line (Fin 3)),
      let p := q.along (Canopy.apartment e l)
      p.GaussianLaw τ ∧ p.Reduces τ

variable [Field K] [NumberField K]

/-- All `Venue` choices at finite places; in particular each
user-specified Cp embedding (`Venue.cp`). -/
structure Comparison (H : Price (Sites E ι) K)
    (V : ∀ v : FinPlace K, Venue v.toPlace)
    (μ : ∀ v, ProbabilityMeasure (Price (Sites E ι) (V v).L)) : Prop where
  -- Includes Radon, full mass of support and individual
  -- bounds at every scale.
  loc : ∀ v, AdelicComparison.Local H (V v) (μ v)
  shape : ∀ v, ∀ q ∈ (μ v).toMeasure.support,
    LocalShape q (V v).tariff ∧
    ∀ r (hr : 0 < r), LocalShape (q.rescale r) ((V v).tariff.times r hr)
  budget : ∀ r, 0 < r → ∀ {α} [Finite α] (F : Format (Sites E ι) α) (t), t ≠ 0 →
    ∀ s : Finset (FinPlace K), (∀ v ∉ s, ∀ i, v.toPlace.abv (t i) ≤ 1) →
    (∑ v ∈ s, v.toPlace.weight *
      ((H.eval F t).unbotD 0 -
       ∫ q, ((q.rescale r).eval F ((V v).f ∘ t)).unbotD 0 ∂(μ v).toMeasure)) ≤
      r * ∑ v : InfinitePlace K, v.toPlace.weight * v.toPlace.logF t
  means : ∀ v, ∃ m : Mean (μ v).toMeasure.support, ∀ f, Integrable f (μ v).toMeasure →
    m (fun x => f x.1) = ∫ q, f q ∂(μ v).toMeasure

def Target : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ι A : Type) [Field A] [CharZero A] [IsAlgClosure ℚ A],
    ∃ H : Price (Sites E ι) A, Geometry H ∧
      ∀ {K} [Field K] [NumberField K] (j : K →+* A)
        (V : ∀ v : FinPlace K, Venue v.toPlace),
        ∃ μ, Comparison (H.over j) V μ

end OAI.NumberTheory.Langlands.Tensor.Tripods
