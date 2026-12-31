module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Algebra
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Positive cone
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

/-- Positive semidefiniteness of the flattened matrix. -/
def PSD (D : Sq n ι) : Prop := (flat D).PosSemidef

variable {D E : Sq n ι}

lemma PSD.flat (h : PSD D) : (flat D).PosSemidef := h
lemma Pos.flat (h : Pos D) : (flat D).PosDef := h
lemma Pos.psd (h : Pos D) : PSD D := h.flat.posSemidef

lemma PSD.zero : PSD (0 : Sq n ι) := PosSemidef.zero

lemma Pos.one [DecidableEq ι] : Pos (1 : Sq n ι) := by
  rw [Pos, flat_one]; exact PosDef.one

lemma PSD.add (h : PSD D) (h' : PSD E) : PSD (D+E) := h.flat.add h'
lemma Pos.add (h : Pos D) (h' : PSD E) : Pos (D+E) := h.flat.add_posSemidef h'

lemma PSD.smul (h : PSD D) {r : ℝ} (hr : 0 ≤ r) : PSD (r • D) := h.flat.smul hr
lemma Pos.smul (h : Pos D) {r : ℝ} (hr : 0 < r) : Pos (r • D) := h.flat.smul hr

lemma PSD.submatrix (h : PSD D) (f : κ → ι) : PSD (D.submatrix f f) :=
  h.flat.submatrix (fun i : κ × Fin n => (f i.1, i.2))

lemma PSD.diag (h : PSD D) (i : ι) : (D i i).PosSemidef :=
  h.flat.submatrix (Prod.mk i)

lemma PSD.sandwich [Fintype κ] [Fintype ι] (h : PSD D) (X : Rect n κ ι) :
    PSD (X * D * Xᴴ) := by
  rw [PSD, flat_mul, flat_mul, flat_conjTranspose]
  exact h.flat.mul_mul_conjTranspose_same _

lemma psd_sqr [Fintype ι] (x : ι → Mat n) : PSD (sqr x) := by
  rw [sqr_eq, PSD, flat_mul, flat_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _


variable [Fintype ι]

section
variable [DecidableEq ι]

private def flatAlg (A : StarSubalgebra ℝ (Mat n)) (ι : Type) [Fintype ι] [DecidableEq ι] :
    StarSubalgebra ℝ (Matrix (ι × Fin n) (ι × Fin n) ℂ) where
  carrier := flat '' {D | Over A D}
  add_mem' := by
    rintro _ _ ⟨D, h, rfl⟩ ⟨E, h', rfl⟩
    exact ⟨D+E, Over.add h h', rfl⟩
  mul_mem' := by
    rintro _ _ ⟨D, h, rfl⟩ ⟨E, h', rfl⟩
    exact ⟨D*E, Over.mul h h', flat_mul ..⟩
  algebraMap_mem' r := by
    exact ⟨r • (1 : Sq n ι), Over.one.smul _, by rw [flat_smul, flat_one, Algebra.smul_def, mul_one]⟩
  star_mem' := by
    rintro _ ⟨D, h, rfl⟩
    exact ⟨Dᴴ, Over.conjTranspose h, rfl⟩

private lemma exists_cfc (h : Over A D) (f : ℝ → ℝ) :
    ∃ E : Sq n ι, Over A E ∧ flat E = cfc f (flat D) := by
  have hcl : IsClosed (flatAlg A ι : Set (Matrix (ι × Fin n) (ι × Fin n) ℂ)) :=
    (flatAlg A ι).toSubmodule.closed_of_finiteDimensional
  exact cfc_mem (𝕜' := ℝ) f (show flat D ∈ flatAlg A ι from ⟨D, h, rfl⟩)

end

open scoped MatrixOrder in
/-- A PSD block matrix is a sum of column squares over A. -/
lemma sum_squares (h : Over A D) (hp : PSD D) :
    ∃ x : ι → ι → Mat n, (∀ i, Column A (x i)) ∧ D = ∑ i, sqr (x i) := by
  classical
  have pos := hp.flat.nonneg
  obtain ⟨E, hE, e⟩ : ∃ E, Over A E ∧ flat E = CFC.sqrt (flat D) := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ pos]
    exact exists_cfc h _
  have he : D = E * Eᴴ := by
    apply flat.injective
    rw [flat_mul, flat_conjTranspose, e,
      (CFC.sqrt_nonneg (flat D)).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ pos]
  refine ⟨fun i j => E j i, hE.column, he.trans ?_⟩
  ext i j : 1
  rw [mul_apply, Matrix.sum_apply]
  rfl

lemma flat_inverse [DecidableEq ι] (D : Sq n ι) : flat (inverse D) = (flat D)⁻¹ := by
  rw [inverse, Equiv.apply_symm_apply]
  congr!

lemma Pos.inverse (hp : Pos D) : Pos (inverse D) := by
  classical
  rw [Pos, flat_inverse]; exact hp.flat.inv

lemma Pos.herm_inverse (hp : Pos D) (h : Herm A D) : Herm A (MatrixVolume.inverse D) := by
  classical
  refine ⟨flat_hermitian.mp hp.inverse.flat.isHermitian, ?_⟩
  obtain ⟨E,hE,e⟩ := exists_cfc h.over (·⁻¹)
  have eq : MatrixVolume.inverse D = E := by
    apply MatrixVolume.flat.injective
    rw [flat_inverse, e]
    generalize hz : MatrixVolume.flat D = X
    have hx : X.PosDef := hz ▸ hp
    obtain ⟨u,rfl⟩ := hx.isUnit
    exact (Matrix.inv_eq_right_inv u.mul_inv).trans
      (cfc_inv_id (R := ℝ) (p := IsSelfAdjoint) u hx.isHermitian).symm
  rw [eq]
  exact hE

lemma Pos.mul_inverse [DecidableEq ι] (hp : Pos D) :
    D * MatrixVolume.inverse D = 1 := by
  apply MatrixVolume.flat.injective
  rw [flat_mul, flat_inverse, flat_one]
  exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hp.flat.isUnit)

private lemma pos_near' {D : Matrix ι ι ℂ} (hp : D.PosDef) :
    ∀ᶠ E in 𝓝 D, E.IsHermitian → E.PosDef := by
  let S : Set (ι → ℂ) := Metric.sphere 0 1
  have hk : IsCompact S := isCompact_sphere _ _
  have hc : Continuous (fun p : Matrix ι ι ℂ × (ι → ℂ) =>
      (star p.2 ⬝ᵥ p.1 *ᵥ p.2).re) :=
    Complex.continuous_re.comp (continuous_snd.star.dotProduct
      (continuous_fst.matrix_mulVec continuous_snd))
  obtain ⟨u,v,hu,-,hD,hS,h⟩ := generalized_tube_lemma
    (s := {D}) isCompact_singleton hk (isOpen_lt continuous_const hc (f := fun _ => (0:ℝ)))
    (by
      rintro ⟨_,y⟩ ⟨rfl,hy⟩
      exact hp.re_dotProduct_pos (x := y) (by rintro rfl; simp [S] at hy))
  filter_upwards [hu.mem_nhds (hD (mem_singleton D))] with E hE he'
  apply PosDef.of_dotProduct_mulVec_pos he'
  intro x hx
  refine Complex.pos_iff.mpr ⟨?_, (he'.im_star_dotProduct_mulVec_self x).symm⟩
  have xn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hxx : ‖x‖⁻¹ • x ∈ S := by simp [S, norm_smul, xn]
  have hp' : 0 < (star (‖x‖⁻¹ • x) ⬝ᵥ E *ᵥ (‖x‖⁻¹ • x)).re := @h (E, ‖x‖⁻¹ • x) ⟨hE,hS hxx⟩
  rw [star_smul, star_trivial, smul_dotProduct, mulVec_smul, dotProduct_smul,
    Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hp'
  have hn : 0 ≤ ‖x‖⁻¹ := by positivity
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp' hn) hn

lemma pos_near (hp : Pos D) : ∀ᶠ E in 𝓝 D, E.IsHermitian → Pos E := by
  filter_upwards [continuous_flat.continuousAt.eventually (pos_near' hp.flat)] with E he h
  exact he (flat_hermitian.mpr h)

lemma isOpen_pos : IsOpen {d : space A ι | Pos d.val} := by
  refine isOpen_iff_mem_nhds.mpr fun d hd => ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually (pos_near hd)] with e he
  exact he (herm e).1

lemma exists_pos_shift [DecidableEq ι] (h : D.IsHermitian) :
    ∃ r : ℝ, 0 < r ∧ Pos (D + r • (1 : Sq n ι)) := by
  have ht : Tendsto (fun ε : ℝ => ε • D + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (show Tendsto id (𝓝 (0:ℝ)) _ from tendsto_id)).smul (tendsto_const_nhds (x := D))).add
      (tendsto_const_nhds (x := 1))
  obtain ⟨ε,hε,hp⟩ := ((eventually_mem_nhdsWithin).and
    (ht.eventually (pos_near Pos.one))).exists
  change 0 < ε at hε
  replace hp := hp ((h.smul (by rfl)).add isHermitian_one)
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  simpa [smul_add,hε.ne'] using hp.smul (inv_pos.mpr hε)

omit [Fintype ι] in
lemma PSD.sum (s : Finset κ) (d : κ → Sq n ι) (h : ∀ i ∈ s, PSD (d i)) :
    PSD (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PSD.zero]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
