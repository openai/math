module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DifferentialSpan
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Graphs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Block charts for finite panels

A finite panel gives a comparison chart on the product of the bases. Its
comparison matrix and discrepancy forms are block diagonal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Set Filter KaehlerDifferential
open scoped Classical Topology

namespace Chart

variable (C : Chart) [DecidableEq C.R]

lemma discrepancyMap_eq_of_decidable (x : C.B → ℂ) (δ : Tests) :
    C.discrepancyMap x δ = (C.comparison x)⁻¹ *
      ((C.comparison x).map (fun a => δ (D ℚ ℂ a)) +
        ∑ b, δ (D ℚ ℂ (x b)) • (C.connectionMatrix x b * C.comparison x)) := by
  convert C.discrepancyMap_eq x δ

lemma Horizontal.mk_of_decidable
    (det : ∀ x ∈ C.dom, (C.comparison x).det ≠ 0)
    (deriv : ∀ x ∈ C.dom, ∀ i j, ∃ g : (C.B → ℂ) →L[ℂ] ℂ,
      HasFDerivWithinAt (fun y => C.comparison y i j) g C.dom x ∧
      ∀ v, g v = - ∑ b, (C.connectionMatrix x b * C.comparison x) i j * v b)
    (local_dom : ∀ x ∈ C.dom, C.dom ∈ 𝓝[algLocus qbar x] x) :
    C.Horizontal :=
  ⟨by convert det, deriv, local_dom⟩

end Chart

namespace Panel

variable (P : Panel)

abbrev BlockIndex := Σ i : P.I, (P.chart i).R

/-- Unflatten (inverse to `Panel.flat`). -/
def unflatten (x : P.Coords → ℂ) : P.Base := fun i b => x ⟨i, b⟩

@[simp] theorem unflatten_flat (x : P.Base) : P.unflatten (P.flat x) = x := rfl

@[simp] theorem flat_unflatten (x : P.Coords → ℂ) : P.flat (P.unflatten x) = x := rfl

/-- Flattened chart of a panel (using classical decidable equality). -/
abbrev blockChart : Chart where
  R := P.BlockIndex
  B := P.Coords
  dom := P.unflatten ⁻¹' P.dom
  comparison x := blockDiagonal' fun i => (P.chart i).comparison (P.unflatten x i)
  conn b := blockDiagonal' fun i =>
    if h : b.1 = i then
      ((P.chart i).conn (h ▸ b.2)).map (fun f => MvPolynomial.rename (Sigma.mk i) f)
    else 0

theorem blockChart_comparison [DecidableEq P.I] (x : P.Coords → ℂ) :
    P.blockChart.comparison x = blockDiagonal' fun i => (P.chart i).comparison (P.unflatten x i) := by
  dsimp only [blockChart]
  congr
  exact Subsingleton.elim _ _

theorem flat_mem_blockChart_dom (x : P.Base) : P.flat x ∈ P.blockChart.dom ↔ x ∈ P.dom := Iff.rfl

variable (x : P.Coords → ℂ)

/-- One component of a tuple. -/
def coordinateProjection (i : P.I) : (P.Coords → ℂ) →L[ℂ] ((P.chart i).B → ℂ) :=
  ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj ⟨i, b⟩

theorem coordinateProjection_apply (i : P.I) : P.coordinateProjection i x = P.unflatten x i := rfl

theorem mapsTo_coordinateProjection (K : CF) (i : P.I) :
    MapsTo (P.coordinateProjection i) (algLocus K x) (algLocus K (P.unflatten x i)) :=
  fun _ hy => algLocus_comp hy (Sigma.mk i)

theorem blockChart_connectionMatrix (j : P.I) (b) :
    P.blockChart.connectionMatrix x ⟨j, b⟩ = blockDiagonal' fun i =>
      if h : j = i then (P.chart i).connectionMatrix (P.unflatten x i) (h ▸ b) else 0 := by
  unfold Chart.connectionMatrix
  dsimp only [blockChart]
  rw [blockDiagonal'_map _ _ (_root_.map_zero _)]
  congr 1
  funext i
  split
  · ext
    rw [map_apply, map_apply, MvPolynomial.aeval_rename]
    rfl
  · exact Matrix.map_zero _ (_root_.map_zero _)

private theorem connectionSum_blockChart (v : P.Coords → ℂ) :
    (∑ b, v b • (P.blockChart.connectionMatrix x b * P.blockChart.comparison x)) = blockDiagonal' fun i =>
      ∑ b, v ⟨i, b⟩ • ((P.chart i).connectionMatrix (P.unflatten x i) b * (P.chart i).comparison (P.unflatten x i)) := by
  rw [Fintype.sum_sigma]
  rw [P.blockChart_comparison]
  simp_rw [blockChart_connectionMatrix, ← blockDiagonal'_mul]
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  by_cases h : i = j
  · subst j
    simp only [blockDiagonal'_apply_eq]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.sum_apply]
    · intro k _ hk
      simp [hk]
    · simp
  · simp [blockDiagonal'_apply_ne _ _ _ h]

variable (hor : ∀ i, (P.chart i).Horizontal)
include hor

private theorem blockChart_mul_blockDiagonal_inverse (hx : x ∈ P.blockChart.dom) :
    P.blockChart.comparison x * (blockDiagonal' fun i => ((P.chart i).comparison (P.unflatten x i))⁻¹) = 1 := by
  rw [P.blockChart_comparison, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  apply congrArg
  funext i
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((hor i).det _ (hx i)))

set_option maxHeartbeats 1000000 in
theorem blockChart_horizontal : P.blockChart.Horizontal := by
  apply Chart.Horizontal.mk_of_decidable _
  · intro y hy
    have E := congrArg det (P.blockChart_mul_blockDiagonal_inverse y hor hy)
    rw [det_mul, det_one] at E
    have hdet := left_ne_zero_of_mul (E.trans_ne one_ne_zero)
    convert hdet
  · rintro y hy r s
    have T (v : P.blockChart.B → ℂ) := congrArg (fun m : Matrix _ _ ℂ => m r s) (P.connectionSum_blockChart y v)
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at T
    simp_rw [mul_comm ((P.blockChart.connectionMatrix y _ * P.blockChart.comparison y) r s)]
    simp_rw [T]
    clear T
    obtain ⟨i, a⟩ := r
    obtain ⟨j, b⟩ := s
    by_cases h : i = j
    · subst j
      obtain ⟨g, hd, hg⟩ := (hor i).deriv _ (hy i) a b
      simp only [blockDiagonal'_apply_eq]
      rw [← coordinateProjection_apply] at hd
      refine ⟨_, hd.comp (s := P.blockChart.dom) y (P.coordinateProjection i).hasFDerivWithinAt
        (fun z hz => hz i), fun v => ?_⟩
      change g (P.coordinateProjection i v) = _
      simp_rw [hg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      simp [coordinateProjection_apply, unflatten, mul_comm]
    · simp only [blockDiagonal'_apply_ne _ _ _ h]
      exact ⟨0, hasFDerivWithinAt_const _ _ _, by simp⟩
  · intro y hy
    change ∀ᶠ z in 𝓝[algLocus qbar y] y, ∀ i, _
    rw [eventually_all]
    intro i
    exact ((P.coordinateProjection i).continuous.continuousWithinAt.tendsto_nhdsWithin
      (P.mapsTo_coordinateProjection y qbar i)).eventually ((hor i).local_dom _ (hy i))

private theorem blockChart_discrepancyMap_unflatten (hx : x ∈ P.blockChart.dom) (δ : Tests) :
    P.blockChart.discrepancyMap x δ = blockDiagonal' (P.discrepancyMap (P.unflatten x) δ) := by
  rw [Chart.discrepancyMap_eq_of_decidable, inv_eq_right_inv (P.blockChart_mul_blockDiagonal_inverse x hor hx),
    P.connectionSum_blockChart x (fun b => δ (D ℚ ℂ (x b))), P.blockChart_comparison, blockDiagonal'_map _ _ (by simp),
    ← blockDiagonal'_add, ← blockDiagonal'_mul]
  apply congrArg
  funext i
  rw [discrepancyMap_apply, Chart.discrepancyMap_eq]
  rfl

variable (y : P.Base)

theorem blockChart_discrepancyMap [DecidableEq P.I] (hy : y ∈ P.dom) (δ : Tests) :
    P.blockChart.discrepancyMap (P.flat y) δ = blockDiagonal' (P.discrepancyMap y δ) := by
  rw [P.blockChart_discrepancyMap_unflatten _ hor hy, unflatten_flat]
  congr
  exact Subsingleton.elim _ _

theorem blockChart_discrepancySpan (hy : y ∈ P.dom) : P.blockChart.discrepancySpan (P.flat y) = P.discrepancySpan y := by
  suffices (P.blockChart.discrepancySpan (P.flat y)).dualAnnihilator = (P.discrepancySpan y).dualAnnihilator by
    simpa using congrArg Submodule.dualCoannihilator this
  ext δ
  simp only [Submodule.mem_dualAnnihilator]
  change P.blockChart.discrepancySpan _ ≤ LinearMap.ker δ ↔ P.discrepancySpan y ≤ LinearMap.ker δ
  rw [← Chart.discrepancyMap_eq_zero, ← discrepancyMap_eq_zero, P.blockChart_discrepancyMap hor y hy]
  rw [← blockDiagonal'_zero, blockDiagonal'_inj]

theorem blockChart_discrepancies [DecidableEq P.I] (hy : y ∈ P.dom) :
    P.blockChart.discrepancies (P.flat y) = blockDiagonal' (fun i => (P.chart i).discrepancies (y i)) := by
  ext r s
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro δ
  rw [map_sub, sub_eq_zero, ← Chart.discrepancyMap_apply, P.blockChart_discrepancyMap hor y hy,
    ← map_apply (f := δ), blockDiagonal'_map _ _ (_root_.map_zero δ)]
  rfl

omit hor in
theorem blockChart_outputs_subset {s : Set ℂ} (h : 0 ∈ s) :
    P.blockChart.outputs (P.flat y) ⊆ s ↔ P.outputs y ⊆ s := by
  rw [Chart.outputs_subset, P.blockChart_comparison, unflatten_flat, outputs_subset]
  constructor
  · intro he i a b
    rw [← blockDiagonal'_apply_eq (fun i => (P.chart i).comparison (y i)) i a b]
    exact he _ _
  · rintro he ⟨i, a⟩ ⟨j, b⟩
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact he i a b
    · rw [blockDiagonal'_apply_ne _ _ _ e]
      exact h

end Panel

end OAI.NumberTheory.Transcendence.IteratedPeriods
