module

public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Riemannian.MetricVolume
public import OAI.Yamabe.Manifolds.Alternating.TopDegree
import OAI.Yamabe.Fredholm.VolumeForm
import OAI.Yamabe.Manifolds.Gram.Gram
import OAI.Yamabe.Manifolds.Solder.Basic
import OAI.Yamabe.Manifolds.Solder.Frame
import OAI.Yamabe.Manifolds.Solder.Orientation

namespace OAI

/-! The volume form in soldered frames. -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}

open Yamabe.Fredholm

lemma Density.col_rn (d : ℕ) :
    Density.col (Rn.equiv d).symm.toContinuousLinearMap = Rn.basis d := by
  ext i j
  rw [Rn.basis_apply]
  exact Pi.single_apply i (1 : ℝ) j

lemma Gram.volForm_rn_basis (d : ℕ) :
    (Gram.std (Rn d)).volForm (LinearOrientation.coordinateOrientation d) d (Rn.basis d) = 1 := by
  rw [← Density.col_rn, Gram.volForm_col _ _ Rn.finrank,
    LinearOrientation.sgn_eq_one_iff.mpr (LinearOrientation.pos_rn d), one_mul]
  apply Gram.density_of_orthonormal
  intro i j
  rw [Density.col_rn, Gram.std_apply, Rn.basis_inner, Rn.basis_apply]

lemma Gram.volForm_rn (d : ℕ) :
    (Gram.std (Rn d)).volForm (LinearOrientation.coordinateOrientation d) d = Alternating.basisDet (Rn.basis d).toBasis := by
  apply Alternating.ext_basis (Rn.basis d).toBasis
  rw [Alternating.basisDet_self]
  exact Gram.volForm_rn_basis d

namespace Solder

variable [FiniteDimensional ℝ E] (θ : Solder X (Rn d)) {x : X}

lemma volForm_eq_pull (hx : (θ x).IsInvertible) :
    θ.metric.volumeForm θ.orient d x =
      Alternating.pull (θ x) (Alternating.basisDet (Rn.basis d).toBasis) := by
  rw [← Gram.volForm_rn]
  exact Gram.volForm_pull _ (θ.finrank hx) (θ.pos_orient hx)

lemma topScalar_volForm (hx : (θ x).IsInvertible) :
    θ.topScalar (θ.metric.volumeForm θ.orient d) x = 1 := by
  rw [topScalar, θ.volForm_eq_pull hx]
  change Alternating.basisDet _ (θ x ∘ θ.frame x) = 1
  rw [show θ x ∘ θ.frame x = (Rn.basis d).toBasis from funext (θ.apply_frame hx),
    Alternating.basisDet_self]

lemma altNorm_volForm (hx : (θ x).IsInvertible) :
    θ.altNorm (θ.metric.volumeForm θ.orient d) x = 1 := by
  rw [← θ.norm_topScalar, θ.topScalar_volForm hx, norm_one]

lemma ratio_eq_topScalar (ω : Form X V d) (hx : (θ x).IsInvertible) :
    θ.metric.ratio θ.orient ω x = θ.topScalar ω x := by
  have h : (θ.metric x).volForm (θ.orient x) d (θ.frame x) = 1 := θ.topScalar_volForm hx
  have r := Gram.volForm_smul_ratio (θ.orient x) (θ.finrank hx)
    (θ.isGramFrame hx).isGram (ω x) (θ.frame x)
  rw [h, one_smul] at r
  exact r

end Solder
end Yamabe.Manifolds

end

end

end OAI
