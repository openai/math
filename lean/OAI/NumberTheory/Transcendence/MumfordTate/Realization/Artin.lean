module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Unit
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArtinSystem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# The Artin example

The Artin cell of a number field. Identification of its de Rham
cohomology, explicit periods and jumps.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix Module

namespace OAI.NumberTheory.Transcendence
open Groups MumfordTate

variable (k : Type) [Field k] [NumberField k] (s : ℚ →+* ℂ)

namespace Cell

def artinFrames [Frames.Existence] : (artin k).Frames s 0 (k →+* ℂ) :=
  .ofB (artinBBasis k (Sp.pt s) ℚ)

variable [Geo.Comparison]

def artinEval : (artin k).HD 0 →ₗ[ℚ] k :=
  let eqv := LinearEquiv.ofBijective _ (bijective_unitD (Classical.arbitrary (k →+* ℂ)))
  AddMonoidHom.toRatLinearMap <|
    eqv.symm.toLinearMap.toAddMonoidHom.comp ((artinPt k).pullD 0).toAddMonoidHom

lemma artinPt_pullD (x) :
    (artinPt k).pullD 0 x = unitD k (artinEval k x) :=
  let eqv := LinearEquiv.ofBijective _ (bijective_unitD (Classical.arbitrary (k →+* ℂ)))
  (eqv.apply_symm_apply _).symm

variable [DecidableEq (k →+* ℂ)] (t : k →+* ℂ)

lemma artinPt_pullMat (i j) :
    (artinPt k).pullMat (Subsingleton.elim ..) (artinFrames k s).b (unitFrames t).b i j =
      if t = j then 1 else 0 := by
  rw [Along.pullMat, LinearMap.toMatrixOver_apply, pullB_artinPt]
  rw [show (artinFrames k s).b = artinBBasis .. from rfl, artinB_artinBBasis]
  split
  · rw [← unitFrames_b_apply t i]
    simp
  · simp

omit [DecidableEq (k →+* ℂ)] in
lemma artinPt_pullDMat (i j) :
    (artinPt k).pullDMat (artinFrames k s).d (unitFrames t).d i j =
      artinEval k ((artinFrames k s).d j) := by
  rw [Along.pullDMat, Basis.toMatrix_apply, artinPt_pullD]
  have h (x : k) : unitD k x = x • (unitFrames t).d i := by
    rw [unitFrames_d_apply, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  simp

lemma artinFrames_period (j) :
    (artinFrames k s).period⁻¹ t j = t (artinEval k ((artinFrames k s).d j)) := by
  have e := Frames.period_along (artinPt k) (Subsingleton.elim ..)
    (artinFrames k s) (unitFrames t)
  rw [unitFrames_period, Units.val_one, Matrix.one_mul] at e
  apply_fun (· * (artinFrames k s).period⁻¹.val) at e
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at e
  have := congr_fun (congr_fun e.symm ()) j
  simp only [Matrix.mul_apply, artinPt_pullMat, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.map_apply, artinPt_pullDMat] at this
  exact this

omit [DecidableEq (k →+* ℂ)] in
lemma bijective_artinEval : Function.Bijective (artinEval k) := by
  classical
  exact RSys.bijective_artin_eval (artinFrames k (algebraMap ℚ ℂ)).d _ _
    (artinFrames_period k _)

def artinD : (artin k).HD 0 ≃ₗ[ℚ] k :=
  .ofBijective _ (bijective_artinEval k)

end Cell

namespace MumfordTate.FrameRule
open Cell

variable [Geo.Comparison] [DecidableEq (k →+* ℂ)] {K : IntermediateField ℚ ℂ} {I : Type*}

lemma jump_artinFrames (R : FrameRule K I) (σ : GalC) (t j) :
    (R.obj (artinFrames k s)).jump σ (σ.toRingHom.comp t) j = if t = j then 1 else 0 := by
  rw [RSys.jump, obj_P, Units.val_mul, Matrix.mul_apply]
  simp_rw [artinFrames_period, RingHom.comp_apply]
  have h := congrArg σ
    (congr_fun (congr_fun (Units.inv_mul (artinFrames k s).period) t) j)
  rw [Matrix.mul_apply] at h
  simp only [artinFrames_period, map_sum, map_mul, Matrix.one_apply, apply_ite σ,
    map_one, map_zero] at h
  exact h

lemma Natural.jumpGauge_artin {R : FrameRule ⊥ I} (hR : R.Natural) (σ : GalC) (t j) :
    (jumpGauge s σ).gl (artin k) 0 (artinBBasis k (Sp.pt s) ℚ) (σ.toRingHom.comp t) j =
      if t = j then 1 else 0 := by
  rw [show artinBBasis k (Sp.pt s) ℚ = (artinFrames k s).b from rfl,
    hR.jump .rat (.bot σ), jump_artinFrames]

lemma Natural.slot_artin {R : FrameRule K I} (hR : R.Natural) (a : I)
    (hk : ∀ t : k →+* ℂ, LandsIn t K) :
    (R.slot a).mat (artinFrames k s) = 1 := by
  rw [← obj_T]
  ext t j
  have h := (hR.along (hk t) (artinPt k) (Subsingleton.elim ..)
    (artinFrames k s) (unitFrames t)).comm a
  rw [hR.obj_unit (hk t), RSys.unit, Units.val_one, Matrix.one_mul] at h
  have := congr_fun (congr_fun h ()) j
  simpa [Matrix.mul_apply, artinPt_pullMat, Matrix.one_apply] using this

end MumfordTate.FrameRule
end OAI.NumberTheory.Transcendence
