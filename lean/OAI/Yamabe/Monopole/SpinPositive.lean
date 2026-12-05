module

public import OAI.Yamabe.Monopole.DualityRepresentations
public import OAI.Yamabe.Monopole.SpinInfinitesimal
public import OAI.Yamabe.Monopole.QuaternionLieAdjoint
public import OAI.Yamabe.Manifolds.Lie.Adjoint

namespace OAI

/-! Positive and negative adjoint actions of SO(4). -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole
open Manifolds
open scoped RealInnerProductSpace

namespace SO4

lemma lie_Ad_rot (s : Spin4) (X : Lie SO4) :
    Lie.Ad SO4 (Spin4.rot s) X = Lie.Ad Spin4 s X := by
  have h := Spin4.rot.dLie_Ad s X
  rw [Spin4.dLie_rot_apply, Spin4.dLie_rot_apply] at h
  exact h.symm

lemma ad_neg_one :
    Lie.Ad Sp1 (-1) = 1 := by
  apply ContinuousLinearEquiv.ext
  funext x
  change Lie.Ad Sp1 (-1) x = x
  rw [Sp1.lie_Ad_apply]
  apply ImaginaryQuaternion.quat_injective
  rw [Sp1.quat_ad]
  simp

/-- Positive adjoint action on SO(4). -/
def adPos : SO4 →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  Spin4.lift ((Lie.Ad Sp1).comp (SmoothGroupHom.fst _ _)) ad_neg_one

lemma adPos_rot (s : Spin4) :
    adPos (Spin4.rot s) = Lie.Ad Sp1 s.1 :=
  Spin4.lift_rot _ _ s

lemma dLie_adPos (X : Lie SO4) :
    adPos.dLie X = Lie.ad Sp1 X.1 := by
  erw [adPos, Spin4.dLie_lift, SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_fst]
  rfl

@[simp] lemma fst_Ad (R : SO4) (X : Lie SO4) :
    (Lie.Ad SO4 R X).1 = adPos R X.1 := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [lie_Ad_rot, adPos_rot]
  have h := (SmoothGroupHom.fst _ _).dLie_Ad s X
  rw [SmoothGroupHom.dLie_fst] at h
  exact h

lemma posProj_Ad (R : SO4) (X : Lie SO4) :
    posProj (Lie.Ad SO4 R X) = adPos R (posProj X) :=
  fst_Ad ..

@[simp] lemma norm_adPos (R : SO4) (x : ImaginaryQuaternion) : ‖adPos R x‖ = ‖x‖ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [adPos_rot, Sp1.lie_Ad_apply]
  exact LinearIsometryEquiv.norm_map ..

lemma norm_posProj_le (X : Lie SO4) : ‖posProj X‖ ≤ ‖X‖ :=
  le_max_left ‖X.1‖ _

/-- Negative adjoint action on SO(4). -/
def adNeg : SO4 →G (ImaginaryQuaternion ≃L[ℝ] ImaginaryQuaternion) :=
  Spin4.lift ((Lie.Ad Sp1).comp (SmoothGroupHom.snd _ _)) ad_neg_one

lemma adNeg_rot (s : Spin4) :
    adNeg (Spin4.rot s) = Lie.Ad Sp1 s.2 :=
  Spin4.lift_rot _ _ s

lemma dLie_adNeg (X : Lie SO4) :
    adNeg.dLie X = Lie.ad Sp1 X.2 := by
  erw [adNeg, Spin4.dLie_lift, SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_snd]
  rfl

@[simp] lemma snd_Ad (R : SO4) (X : Lie SO4) :
    (Lie.Ad SO4 R X).2 = adNeg R X.2 := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [lie_Ad_rot, adNeg_rot]
  have h := (SmoothGroupHom.snd _ _).dLie_Ad s X
  rw [SmoothGroupHom.dLie_snd] at h
  exact h

lemma negProj_Ad (R : SO4) (X : Lie SO4) :
    negProj (Lie.Ad SO4 R X) = adNeg R (negProj X) :=
  snd_Ad ..

@[simp] lemma norm_adNeg (R : SO4) (x : ImaginaryQuaternion) : ‖adNeg R x‖ = ‖x‖ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [adNeg_rot, Sp1.lie_Ad_apply]
  exact LinearIsometryEquiv.norm_map ..

lemma norm_negProj_le (X : Lie SO4) : ‖negProj X‖ ≤ ‖X‖ :=
  le_max_right _ ‖X.2‖

@[simp] lemma norm_Ad (R : SO4) (X : Lie SO4) : ‖Lie.Ad SO4 R X‖ = ‖X‖ := by
  change max ‖(Lie.Ad SO4 R X).1‖ ‖(Lie.Ad SO4 R X).2‖ = max ‖X.1‖ ‖X.2‖
  rw [fst_Ad, snd_Ad, norm_adPos, norm_adNeg]

end SO4

namespace DualityComponents

lemma axes_rot (R : SO4) (t : DualityComponents ℝ) :
    axes (rot R t) = SO4.adPos R (axes t) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, spin_real, axes_spinMat, SO4.adPos_rot, Sp1.lie_Ad_apply]

lemma axes_rotAnti (R : SO4) (t : DualityComponents ℝ) :
    axes (rotAnti R t) = SO4.adNeg R (axes t) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, spin_real, axes_spinMat, SO4.adNeg_rot, Sp1.lie_Ad_apply]

end DualityComponents
end Yamabe.Monopole

end

end OAI
