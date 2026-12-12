module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler

/-!
# Inverse norm bounds from the successive minima basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Arith Module

universe u
variable {n : Type u} [Fintype n] [DecidableEq n]

local notation "B" => Pi.basisFun ℝ n

lemma gl_bound [GonLaws.{u}] {A : Matrix n n ℝ} (hA : IsUnit A)
    {δ : ℝ} (hδ : 0 < δ) (hl : ∀ v : n → ℤ, v ≠ 0 → δ ≤ ‖A *ᵥ iv ℝ v‖) :
    ∃ U : Matrix n n ℤ, IsUnit U ∧ ‖(A * ix ℝ U)⁻¹‖ ≤ gonError (Fintype.card n) / δ := by
  obtain ⟨b,hb⟩ : ∃ b : Basis n ℝ (n → ℝ), (B).toMatrix b = A := by
    use (B).map (A.toLinearEquiv' hA.invertible)
    ext i j
    simp [Basis.toMatrix_apply]
    change (A *ᵥ Pi.single j 1) i = _
    simp
  let L := Submodule.span ℤ (Set.range b)
  have low (i : Fin (Fintype.card n)) : δ ≤ latticeMin L i := by
    obtain ⟨x,hx,hn,he⟩ := (discreteCost_lattice L).exists_eq (i := i.val) (by simp)
    let v : n → ℤ := (b.restrictScalars ℤ).repr ⟨x,hx⟩
    have hv : iv ℝ v = (b.repr x : n → ℝ) :=
      funext (b.restrictScalars_repr_apply ℤ ⟨x,hx⟩)
    have ha : A *ᵥ iv ℝ v = x := by
      rw [← hb, hv, b.toMatrix_mulVec_repr]
      ext; simp
    change δ ≤ minimum _ _ _ _
    rw [← he, ← ha]
    exact hl v (fun h => hn (by rw [← ha,h]; simp))
  let e := Fintype.equivFin n
  obtain ⟨d,hd⟩ := GonLaws.basis L e
  let c := d.ofZLatticeBasis ℝ L
  let U := (b.restrictScalars ℤ).toMatrix d
  have hu : ix ℝ U = b.toMatrix c := by
    ext i j
    rw [Basis.toMatrix_apply, show c j = d j from Basis.ofZLatticeBasis_apply ..]
    exact b.restrictScalars_repr_apply ℤ (d j) i
  refine ⟨U, ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one (d.toMatrix (b.restrictScalars ℤ)) ?_
    rw [show U = _ from rfl, Basis.toMatrix_mul_toMatrix]
    simp
  rw [← hb, hu, Basis.toMatrix_mul_toMatrix, inv_eq_left_inv
    (show c.toMatrix B * (B).toMatrix c = 1 by rw [Basis.toMatrix_mul_toMatrix]; simp)]
  apply (Matrix.norm_le_iff (div_nonneg (zero_le_one.trans (gonError_ge _)) hδ.le)).mpr
  intro i j
  rw [Real.norm_eq_abs, Basis.toMatrix_apply, le_div_iff₀' hδ]
  apply le_trans (mul_le_mul_of_nonneg_right (low (e i)) (abs_nonneg _))
  simpa [c, Pi.norm_single] using (hd i).2 (B j)

theorem BasisBounds.assemblyStep [GonLaws.{u}] : BasisBounds.{u} := by
  constructor
  intro n _ _ δ hδ
  have hq : Continuous (qv (1 : Matrix n n ℝ)) :=
    continuous_qv.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hq (continuous_const (y := δ))).mem_nhds (x := 0) (by simpa))
  have hc : Continuous (fun F : Matrix n n ℝ => ‖F * Fᵀ‖) := by fun_prop
  obtain ⟨C,_,hC⟩ := compact_bound (isCompact_closedBall 0 (gonError (Fintype.card n) / ε))
    hc.continuousOn
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro A ha ht
  obtain ⟨F,hF,rfl⟩ := pos_factor ha
  have hl (v) (hv : v ≠ 0) : ε ≤ ‖F *ᵥ iv ℝ v‖ := by
    by_contra! h
    have h' : qv 1 (F *ᵥ iv ℝ v) < δ := he (by simpa using h)
    rw [← qv_pull, Matrix.mul_one] at h'
    exact h'.not_ge (ht v hv)
  obtain ⟨U,hU,hb⟩ := gl_bound hF hε hl
  refine ⟨U, hU, le_max_of_le_right ?_⟩
  rw [← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, Matrix.mul_inv_rev,
    ← transpose_nonsing_inv]
  exact hC _ (by simpa)

/-- Also the weak GL bound gives the usual Mahler compactness theorem. -/
theorem assemblyStepMahler [GonLaws.{u}] : MahlerCompact.{u} := by
  constructor
  intro n _ _ d δ hδ
  have he : Topology.IsEmbedding (Units.val : GL n ℝ → Matrix n n ℝ) :=
    Units.isEmbedding_val_mk'
      (fun _ h => (continuous_inv_at h).continuousWithinAt)
      (fun U => inv_eq_right_inv (Units.mul_inv U))
  have hc := compact_inv_bound (n := n) (gonError (Fintype.card n) / δ) d
  refine ⟨_, he.isInducing.isCompact_preimage' hc (fun A h => h.1), ?_⟩
  intro A hd hl
  obtain ⟨U,⟨M,rfl⟩,hb⟩ := gl_bound A.isUnit hδ hl
  refine ⟨M, Units.isUnit _, hb, ?_⟩
  change |(A.val * ix ℝ M.val).det| ≤ d
  rcases det_ix_unit ℝ M.isUnit with hm | hm <;> simpa [det_mul, hm]

end OAI.NumberTheory.Transcendence.Exponential.Siegel
