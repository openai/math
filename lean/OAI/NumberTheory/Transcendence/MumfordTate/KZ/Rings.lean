module
import Mathlib.Analysis.Complex.IsIntegral
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Fields
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.UnitsDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Determinant
public import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# KZ / geometric identification of period rings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ

open AlgebraicGeometry
open Set Filter Topology
open MumfordTate Groups Cell Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

section
open Round
variable [ArchTateTheory] [HComparisonTheorem] [RatGenMHS] [RegularMu]

/-- Archimedean analogue of `Round.det_period`. -/
lemma det_period {X : HSys n} (hx : HGeometric X) :
    ∃ z : ℤ, X.P.val.det / tatePeriod ^ z ∈ qbar := by
  let Y := X.sum hTate.dual
  let e : n ⊕ Unit := .inr ()
  have hc : Y.HComparison :=
    HGeometric.hComparison (.sum hx (.dual geometric_hTate))
  obtain ⟨z, hz⟩ := (characterLaw_mt X
    (positiveTate_dual hTate_tateAction) hc.mhs).det_zpow (tate_sum_mt X _ _)
  have tau_eq : tau e Y.P = tatePeriod⁻¹ := by
    rw [RSys.sum_P, tau_glSum, RSys.dual_P, glDual_unit, det_unique,
      ← gl1_val, map_inv, gl1_hTate_P]
    simp
  have h : IsRationalPoint qbar (Y.P.val.det / tau e Y.P ^ z) := by
    intro σ hσ
    let g := Y.jump σ
    have hg : g ∈ Y.mt id := hc.group_eq ▸ Y.jump_mem_group hσ
    have hj : twist σ Y.P = Y.P * g := (mul_inv_cancel_left ..).symm
    change σ _ = _
    rw [map_div₀, map_zpow₀,
      show σ _ = (twist σ Y.P).val.det from σ.map_det _]
    rw [show σ (tau e Y.P) = tau e (twist σ Y.P) from rfl, hj, Units.val_mul,
      Matrix.det_mul, show tau e (Y.P*g) = _ from tau_glSum_mul _ _, mul_zpow,
      ← hz g hg]
    exact mul_div_mul_right _ _ g.det.ne_zero
  have hdet : Y.P.val.det = X.P.val.det * tau e Y.P := by
    rw [RSys.sum_P, tau_glSum, glSum_val, det_fromBlocks_zero₂₁]
  rw [hdet, tau_eq] at h
  obtain ⟨a, ha⟩ := isRationalPoint_iff.mp h
  refine ⟨1-z, ?_⟩
  rw [show _ / _ = (a : ℂ) from ?_]
  · exact a.property
  rw [show (a : ℂ) = _ from ha, zpow_sub₀ tatePeriod_ne_zero, zpow_one, _root_.inv_zpow]
  ring

end

variable {K : IntermediateField ℚ ℂ}

lemma matrixAlg_le_of_inv (p : GL n ℂ) (A : Subalgebra K ℂ)
    (hi : ∀ a b, p⁻¹ a b ∈ A) (hd : p.val.det ∈ A) :
    matrixAlg K p ≤ A := by
  refine matrixAlg_le_iff.mpr ⟨fun a b => ?_, hi⟩
  let q : Matrix n n A := of fun a b => ⟨_, hi a b⟩
  have h : p.val.det • adjugate p⁻¹.val = p.val := by
    conv_rhs => rw [← Matrix.one_mul p.val, ← adjugate_one, ← p.mul_inv]
    rw [adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one]
  change p.val a b ∈ A
  rw [← h, Matrix.smul_apply]
  refine mul_mem hd ?_
  change adjugate (A.val.mapMatrix q) a b ∈ A
  rw [← A.val.map_adjugate]
  exact (adjugate q a b).2


lemma le_localized : periodRing ≤ localized := le_sup_left

lemma pi_inv_localized : (Real.pi : ℂ)⁻¹ ∈ localized :=
  (le_sup_right : Algebra.adjoin qbar {(Real.pi : ℂ)⁻¹} ≤ localized)
    (Algebra.subset_adjoin rfl)

lemma tate_localized (hp : PiPeriod) (z : ℤ) : tatePeriod ^ z ∈ localized := by
  have hi : Complex.I ∈ qbar := (Complex.isIntegral_I ℚ)
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, tatePeriod]
    exact pow_mem (mul_mem (mul_mem (by simp) (le_localized hp))
      (localized.algebraMap_mem ⟨_, hi⟩)) _
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, tatePeriod, _root_.mul_inv_rev, _root_.mul_inv_rev]
    exact pow_mem (mul_mem (localized.algebraMap_mem ⟨_, qbar.inv_mem hi⟩)
      (mul_mem pi_inv_localized (localized.algebraMap_mem
        ⟨_, qbar.inv_mem (by simp)⟩))) _

variable [ArchTateTheory]
variable {I : Type*} (R : FrameRule K I)

lemma localized_le_geom [CellCapture] : localized ≤ geom R := by
  refine sup_le (periodRing_le_geom _) (Algebra.adjoin_le_iff.mpr
    (singleton_subset_iff.mpr ?_))
  have h := RSys.Pred.mem_periodRing
    (R.geometric_rat (Gm.frames (algebraMap ℚ ℂ))) () ()
  rw [FrameRule.obj_P, Gm.frames_period, ← gl1_val, map_inv,
    gl1.apply_symm_apply, Units.val_inv_eq_inv_val, val_tatePeriodUnit] at h
  change _ ∈ geom R
  rw [show (Real.pi : ℂ)⁻¹ = tatePeriod⁻¹ * (2 * Complex.I) by
    unfold tatePeriod; field_simp]
  have hi : Complex.I ∈ qbar := (Complex.isIntegral_I ℚ)
  exact mul_mem h ((geom R).algebraMap_mem ⟨_, mul_mem (by simp) hi⟩)

variable [HComparisonTheorem] [RatGenMHS] [RegularMu] [CellReverse]

lemma geom_le_localized (hp : PiPeriod) (hk : K ≤ qbar) : geom R ≤ localized := by
  let A : Subalgebra K ℂ :=
    { localized with algebraMap_mem' :=
        fun z => localized.algebraMap_mem ⟨_, hk z.2⟩ }
  change R.Geometric.periodRing ≤ A
  refine geom_le_of_rat R (fun X i n _ _ r => matrixAlg_le_of_inv _ _
    (fun a b => le_localized (CellReverse.mem r a b)) ?_)
  obtain ⟨z, hz⟩ := det_period ((archRule qbar).geometric_rat r)
  change r.period.val.det ∈ localized
  rw [← div_mul_cancel₀ r.period.val.det (zpow_ne_zero z tatePeriod_ne_zero)]
  exact mul_mem (localized.algebraMap_mem ⟨_, hz⟩) (tate_localized hp z)

variable [CellCapture]

lemma geom_eq (hp : PiPeriod) (hk : K ≤ qbar) :
    (R.Geometric.periodRing : Set ℂ) = localized :=
  le_antisymm (geom_le_localized R hp hk) (localized_le_geom R)

theorem Rings.assemblyStep (hp : PiPeriod) : Rings where
  arch hk := geom_eq _ hp hk
  sys _ _ hk := geom_eq _ hp hk

end OAI.NumberTheory.Transcendence.KZ
