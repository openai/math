module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Basic Borel structures for homogeneous spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open MeasureTheory
open Matrix
open scoped Matrix.Norms.Operator

/-- Invariant probability on the homogeneous space. -/
def HaarProb {G : Type*} [Group G] [MeasurableSpace G]
    (Γ : Subgroup G) (μ : Measure (G ⧸ Γ)) : Prop :=
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure G _ μ

scoped instance matrixMeas {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

open TopologicalSpace

scoped instance matrixBorel {m n R : Type*} [Countable m] [Countable n]
    [MeasurableSpace R] [TopologicalSpace R] [SecondCountableTopology R] [BorelSpace R] :
    BorelSpace (Matrix m n R) :=
  inferInstanceAs (BorelSpace (m → n → R))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma gl_open : Topology.IsOpenEmbedding (fun g : GL ι ℝ => g.val) :=
  Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)

scoped instance gl_borel : BorelSpace (GL ι ℝ) := by
  constructor
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace (Matrix ι ι ℝ)) = _
  rw [(show (inferInstance : MeasurableSpace (Matrix ι ι ℝ)) = _ from BorelSpace.measurable_eq), ← borel_comap]
  exact congrArg _ gl_open.isInducing.eq_induced.symm

scoped instance gl_polish : PolishSpace (GL ι ℝ) := by
  have : PolishSpace (Matrix ι ι ℝ) := inferInstanceAs (PolishSpace (ι → ι → ℝ))
  have := (gl_open (ι := ι)).isOpen_range.polishSpace
  exact gl_open.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

scoped instance gl_loc : LocallyCompactSpace (GL ι ℝ) := by
  have : LocallyCompactSpace (Matrix ι ι ℝ) := inferInstanceAs (LocallyCompactSpace (ι → ι → ℝ))
  exact gl_open.locallyCompactSpace

variable (G : Subgroup (GL ι ℝ)) [hG : IsClosed (G : Set (GL ι ℝ))]

scoped instance group_polish : PolishSpace G := hG.polishSpace
scoped instance group_loc : LocallyCompactSpace G := hG.locallyCompactSpace


end OAI.NumberTheory.Transcendence.Exponential.Flow
