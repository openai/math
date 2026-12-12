module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Global
public import OAI.NumberTheory.Transcendence.Shared.Compound

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}

namespace TestSystem

def Pulls {e : Type} (A : TestSystem S d) (B : TestSystem S e)
    (f : (d → K) →ₗ[K] (e → K)) : Prop :=
  ∀ v, (A.test v).Pulls (B.test v) f

variable [Fintype d]

/-- Minimizing basis, sorted by the equivalence e. -/
def Minimizes (A : TestSystem S d) (t : ℝ) (e : d ≃ Fin (Fintype.card d))
    (b : Basis d K (d → K)) : Prop :=
  ∀ i, A.ht t (b i) = A.minimum t (e i).val

/-- Attainment of a limiting vector along a sequence t tending to infinity. -/
structure Profile (A : TestSystem S d) (t : ℕ → ℝ) (α : ℕ → ℝ) : Prop where
  times : Tendsto t atTop atTop
  tendsto (i : ℕ) : i < Fintype.card d →
    Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))
  mono : MonotoneOn α (Set.Iio (Fintype.card d))
  sum : ordinate α (Fintype.card d) = A.cost ⊤

end TestSystem


/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

def basisMat (b : Basis d L (d → L)) : Matrix d d L :=
  Matrix.of (fun i j => b j i)

lemma basisMat_col (b : Basis d L (d → L)) : (basisMat b).col = b := rfl

variable [Fintype d]

lemma basisMat_unit [DecidableEq d] (b : Basis d L (d → L)) : IsUnit (basisMat b) :=
  Matrix.linearIndependent_cols_iff_isUnit.mp b.linearIndependent

lemma compound_basisMat_li (k : ℕ) (b : Basis d L (d → L)) :
    LinearIndependent L ((basisMat b).compound k).col := by
  classical
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr
    (Matrix.compound_isUnit k (basisMat_unit b))

def compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    Basis (Set.powersetCard d k) L (Set.powersetCard d k → L) :=
  Basis.mk (compound_basisMat_li k b)
    ((compound_basisMat_li k b).span_eq_top_of_card_eq_finrank'
      (finrank_fintype_fun_eq_card L).symm).ge

lemma compoundBasis_apply (k : ℕ) (b : Basis d L (d → L)) (I : Set.powersetCard d k) :
    compoundBasis k b I = ((basisMat b).compound k).col I := by
  simp [compoundBasis]

lemma basisMat_compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    basisMat (compoundBasis k b) = (basisMat b).compound k := by
  ext i j
  exact congrFun (compoundBasis_apply k b j) i
end

namespace BasisSystem
variable [Fintype d]

lemma unit [DecidableEq d] (B : BasisSystem S d) (v) : IsUnit (B.matrix v) :=
  Matrix.linearIndependent_rows_iff_isUnit.mp (B.li v)

def compound (B : BasisSystem S d) (k : ℕ) : BasisSystem S (Set.powersetCard d k) where
  matrix v := (B.matrix v).compound k
  wt v I := ∑ i ∈ I.val, B.wt v i
  li v := by
    classical
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr
      (Matrix.compound_isUnit k (B.unit v))

lemma matrix_compound (B : BasisSystem S d) (k : ℕ) (v) :
    (B.compound k).matrix v = (B.matrix v).compound k := rfl

lemma wt_compound (B : BasisSystem S d) (k : ℕ) (v) (I) :
    (B.compound k).wt v I = ∑ i ∈ I.val, B.wt v i := rfl

/-- Height estimates for compound coordinates with respect to a
minimizing basis. The constant C can be chosen independent of the time
parameter and basis. -/
structure WedgeBounds (B : BasisSystem S d) (k : ℕ) (C : ℝ) (t : ℝ)
    (e : d ≃ Fin (Fintype.card d)) (b : Basis d K (d → K)) : Prop where
  upper (I : Set.powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b I) ≤
      (∑ i ∈ I.val, B.toTest.minimum t (e i).val) + C
  lower (I : Set.powersetCard d k) (x) (hx : (compoundBasis k b).repr x I ≠ 0) :
    (∑ i ∈ I.val, B.toTest.minimum t (e i).val) - C ≤
       (B.compound k).toTest.ht t x

end BasisSystem

/-! ## Assembly interface -/

class GeometryResults : Prop where
  polygon : PolygonTheorem
  stableHull {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U
  retract {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] {e : Type} [Fintype e] {A : TestSystem S d} {B : TestSystem S e}
      (h : B.Converges)
      (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
      (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges
  semistable {K : Type} [Field K] [NumberField K] {S : Marks K} (E : LocalCoeff S) (h : ¬ JointSubspace S E) :
    ∃ (d : Type) (_ : Fintype d) (B : BasisSystem S d)
      (t : ℕ → ℝ) (x : ℕ → d → K) (s₀ s : ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U : Submodule K (d → K), s * (finrank K U : ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, B.toTest.ht (t n) (x n) ≤ s₀ * t n)
  minimum_mono {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) (t : ℝ) :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d))
  shortest {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (t : ℝ) {x} (hx : x ≠ 0) :
    A.minimum t 0 ≤ A.ht t x
  minimizing {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (t : ℝ) (e : d ≃ Fin (Fintype.card d)) :
    ∃ b, A.Minimizes t e b
  minsum {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C
  representative {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d) :
    ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
      ∃ c : K, c ≠ 0 ∧
        (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ Real.exp (A.ht t x + C)) ∧
        (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1)
  profile {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α
  divergence {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (A : TestSystem S d)
      (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k
  wedge {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (B : BasisSystem S d)
      (k : ℕ) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ e b, B.toTest.Minimizes t e b → B.WedgeBounds k C t e b
  wedge_min {K : Type} [Field K] [NumberField K] {S : Marks K}
      {d : Type} [Fintype d] (B : BasisSystem S d)
      (k : ℕ) (hk : k ≤ Fintype.card d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C

end OAI.NumberTheory.Transcendence.CurvePeriods
