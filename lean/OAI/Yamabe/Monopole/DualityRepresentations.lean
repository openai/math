module

public import OAI.Yamabe.Monopole.SpinMix
public import OAI.Yamabe.Monopole.SpinSmooth
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace OAI

/-! self-dual components representations. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole.DualityComponents

open Manifolds
open scoped Quaternion ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section Aux
variable [NormedSpace ℝ E]
local notation "SupportedHomeomorphisms" => E ≃L[ℝ] E
local notation "End" => E →L[ℝ] E

private lemma smooth_glMul : Smooth ⊤
    (fun p : (SupportedHomeomorphisms) × (SupportedHomeomorphisms) => p.1 * p.2) := by
  apply (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
  have m : Smooth ⊤ (fun p : (End) × (End) => p.1 * p.2) :=
    Smooth.of_contDiff (contDiff_fst.mul contDiff_snd)
  have h : Smooth ⊤ (clePair (E:=E) (F:=E)) := smooth_induced continuous_clePair
  exact (m.comp ((h.fst.comp smooth_fst).prodMk (h.fst.comp smooth_snd))).prodMk
    (m.comp ((h.snd.comp smooth_snd).prodMk (h.snd.comp smooth_fst)))

end Aux

private def spinExt (q : ℍ) : DualityComponents ℝ →L[ℝ] DualityComponents ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun t := axes.symm (ImaginaryQuaternion.im (q * ImaginaryQuaternion.quat (axes t) * Sp1.qstar q))
    map_add' := by intros; simp [mul_add, add_mul]
    map_smul' := by intros; simp
  }

private lemma spinExt_apply (q : ℍ) (t : DualityComponents ℝ) :
    spinExt q t = axes.symm (ImaginaryQuaternion.im (q * ImaginaryQuaternion.quat (axes t) * Sp1.qstar q)) := rfl

private lemma smooth_spinExt : Smooth ⊤ spinExt := by
  apply Smooth.of_contDiff
  rw [contDiff_clm_apply_iff]
  intro t
  simp only [spinExt_apply]
  have h : ContDiff ℝ ∞ (fun q : ℍ => q * ImaginaryQuaternion.quat (axes t) * Sp1.qstar q) :=
    (contDiff_id.mul contDiff_const).mul Sp1.qstar.contDiff
  exact axes.symm.toContinuousLinearEquiv.contDiff.comp (ImaginaryQuaternion.im.contDiff.comp h)

lemma smooth_spinMat : Smooth ⊤ spinMat := by
  have he : ⇑spinMat = spinExt ∘ Sp1.coe := by
    funext g; ext t : 1
    rw [spinMat_apply, Function.comp_apply, spinExt_apply, Sp1.qstar_apply, Sp1.ad_apply]
  rw [he]; exact smooth_spinExt.comp Sp1.smooth_coe

local notation "GL" => DualityComponents E ≃L[ℝ] DualityComponents E

section
variable [NormedSpace ℝ E]

lemma smooth_spinL : Smooth ⊤ (spinL (E:=E)) :=
  (Smooth.of_contDiff (mix (E:=E)).contDiff).comp smooth_spinMat

lemma spinL_mul (g h : Sp1) (x : DualityComponents E) :
    spinL (g * h) x = spinL g (spinL h x) := by rw [map_mul]; rfl

def spin : Sp1 →G (GL) where
  toFun g := .equivOfInverse (spinL g) (spinL g⁻¹)
    (by intro; rw [← spinL_mul, inv_mul_cancel, map_one]; rfl)
    (by intro; rw [← spinL_mul, mul_inv_cancel, map_one]; rfl)
  map_one' := by ext x : 2; change spinL 1 x = _; rw [map_one]; rfl
  map_mul' := by intros; ext x : 2; exact spinL_mul ..
  smooth' := by
    apply (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
    exact smooth_spinL.prodMk (smooth_spinL.comp SmoothGroup.smooth_inv)

lemma spin_eq (g : Sp1) (x : DualityComponents E) : spin g x = mix (spinMat g) x := rfl

lemma spin_coord (g : Sp1) (x : DualityComponents E) (i : Fin 3) :
    spin g x i = ∑ j, spinMat g (unitVec j) i • x j :=
  mix_apply ..

@[simp] lemma spin_pure (g : Sp1) (t : DualityComponents ℝ) (x : E) :
    spin g (pureTensor t x) = pureTensor (spinMat g t) x :=
  mix_pure ..

@[simp] lemma spin_neg (g : Sp1) : (spin (E:=E)) (-g) = spin g := by
  ext x : 2; simp [spin_eq]

lemma mapL_spin [NormedSpace ℝ F] (T : E →L[ℝ] F) (g : Sp1) (x : DualityComponents E) :
    mapL T (spin g x) = spin g (mapL T x) :=
  (mix_mapL ..).symm

lemma dot_spinMat (g : Sp1) (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot (spin g x) (spinMat g t) = dot x t :=
  dot_mix _ (inner_spinMat _) ..

lemma dot_spin (g : Sp1) (x : DualityComponents E) (t : DualityComponents ℝ) :
    dot (spin g x) t = dot x (spinMat g⁻¹ t) := by
  rw [← dot_spinMat g x]
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

lemma spin_coord_dot (g : Sp1) (x : DualityComponents E) (i : Fin 3) :
    spin g x i = dot x (spinMat g⁻¹ (unitVec i)) := by
  rw [← dot_spin, dot_unitVec]

local notation "SupportedHomeomorphisms" => E ≃L[ℝ] E

def mapG : (SupportedHomeomorphisms) →G (GL) where
  toFun g := .equivOfInverse (mapL g) (mapL g.symm)
    (by intro; ext; simp)
    (by intro; ext; simp)
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl
  smooth' := by
    have h : Smooth ⊤ (clePair (E:=E) (F:=E)) := smooth_induced continuous_clePair
    have m : Smooth ⊤ (mapL (E:=E) (F:=E)) := Smooth.of_contDiff (mapL (E:=E) (F:=E)).contDiff
    exact (smooth_induced_iff isEmbedding_clePair.isInducing).mpr
      ((m.comp h.fst).prodMk (m.comp h.snd))

lemma mapG_apply (g : SupportedHomeomorphisms) (x : DualityComponents E) :
    mapG g x = mapL g x := rfl

@[simp] lemma mapG_coord (g : SupportedHomeomorphisms) (x : DualityComponents E) (i : Fin 3) :
    mapG g x i = g (x i) := rfl

def withMap {G : Type*} [Group G] [TopologicalSpace G] [Space G]
    (ρ : G →G (GL))
    (h : ∀ (g : G) (T : E →L[ℝ] E) (x : DualityComponents E), mapL T (ρ g x) = ρ g (mapL T x)) :
    (G × (SupportedHomeomorphisms)) →G (GL) where
  toFun p := mapG p.2 * ρ p.1
  map_one' := by simp
  map_mul' a b := by
    have he : mapG b.2 * ρ a.1 = ρ a.1 * mapG b.2 := by
      ext x : 2
      exact h a.1 b.2 x
    rw [Prod.snd_mul, Prod.fst_mul, map_mul, map_mul, mul_assoc,
      ← mul_assoc (mapG b.2), he, mul_assoc, mul_assoc]
  smooth' := by
    exact smooth_glMul.comp ((mapG.smooth.comp smooth_snd).prodMk (ρ.smooth.comp smooth_fst))

/-- Self-dual rotation representation. -/
def rot : SO4 →G (GL) :=
  Spin4.lift (spin.comp (SmoothGroupHom.fst _ _)) (by simp)

@[simp] lemma rot_rot (s : Spin4) :
    rot (E:=E) (Spin4.rot s) = spin s.1 :=
  Spin4.lift_rot _ _ s

lemma mapL_rot [NormedSpace ℝ F] (T : E →L[ℝ] F) (R : SO4) (x : DualityComponents E) :
    mapL T (rot R x) = rot R (mapL T x) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, rot_rot, mapL_spin]

/-- Combined rotation and coefficient action. -/
def rotMap : (SO4 × (SupportedHomeomorphisms)) →G (GL) :=
  withMap rot (fun R T => mapL_rot T R)

lemma rotMap_apply (p : SO4 × (SupportedHomeomorphisms)) (x : DualityComponents E) :
    rotMap p x = mapL p.2 (rot p.1 x) := rfl

/-- Anti-self-dual rotation representation. -/
def rotAnti : SO4 →G (GL) :=
  Spin4.lift (spin.comp (SmoothGroupHom.snd _ _)) (by simp)

@[simp] lemma rotAnti_rot (s : Spin4) :
    rotAnti (E:=E) (Spin4.rot s) = spin s.2 :=
  Spin4.lift_rot _ _ s

lemma mapL_rotAnti [NormedSpace ℝ F] (T : E →L[ℝ] F) (R : SO4) (x : DualityComponents E) :
    mapL T (rotAnti R x) = rotAnti R (mapL T x) := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, rotAnti_rot, mapL_spin]

/-- Combined rotation and coefficient action. -/
def rotMapAnti : (SO4 × (SupportedHomeomorphisms)) →G (GL) :=
  withMap rotAnti (fun R T => mapL_rotAnti T R)

lemma rotMapAnti_apply (p : SO4 × (SupportedHomeomorphisms)) (x : DualityComponents E) :
    rotMapAnti p x = mapL p.2 (rotAnti p.1 x) := rfl

end

@[simp] lemma spin_real (g : Sp1) (t : DualityComponents ℝ) :
    spin g t = spinMat g t := mix_real ..

variable [InnerProductSpace ℝ E]

@[simp] lemma norm_spin (g : Sp1) (x : DualityComponents E) : ‖spin g x‖ = ‖x‖ :=
  norm_mix _ (inner_spinMat _) x

@[simp] lemma inner_spin (g : Sp1) (x y : DualityComponents E) :
    ⟪spin g x, spin g y⟫ = ⟪x,y⟫ :=
  inner_mix _ (inner_spinMat _) x y

@[simp] lemma norm_rot (R : SO4) (x : DualityComponents E) :
    ‖rot R x‖ = ‖x‖ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, norm_spin]

@[simp] lemma inner_rot (R : SO4) (x y : DualityComponents E) :
    ⟪rot R x, rot R y⟫ = ⟪x,y⟫ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rot_rot, inner_spin]

lemma norm_rotMap (p : SO4 × (E ≃L[ℝ] E)) (h : ∀ x, ‖p.2 x‖ = ‖x‖)
    (x : DualityComponents E) : ‖rotMap p x‖ = ‖x‖ := by
  rw [rotMap_apply, norm_mapL _ h, norm_rot]

@[simp] lemma norm_rotAnti (R : SO4) (x : DualityComponents E) :
    ‖rotAnti R x‖ = ‖x‖ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, norm_spin]

@[simp] lemma inner_rotAnti (R : SO4) (x y : DualityComponents E) :
    ⟪rotAnti R x, rotAnti R y⟫ = ⟪x,y⟫ := by
  obtain ⟨s,rfl⟩ := Spin4.surjective_rot R
  rw [rotAnti_rot, inner_spin]

lemma norm_rotMapAnti (p : SO4 × (E ≃L[ℝ] E)) (h : ∀ x, ‖p.2 x‖ = ‖x‖)
    (x : DualityComponents E) : ‖rotMapAnti p x‖ = ‖x‖ := by
  rw [rotMapAnti_apply, norm_mapL _ h, norm_rotAnti]

end Yamabe.Monopole.DualityComponents

end

end OAI
