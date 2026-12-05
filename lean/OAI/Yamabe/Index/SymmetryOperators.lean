module

public import OAI.Yamabe.Index.SymbolSymmetries
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Operators on configurations and outputs

A pattern on the bundle induces smooth fiberwise linear operators on
configuration differences and on outputs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

section Chiral

private lemma conj_spin (s : Sp1) (f : Spinor ≃L[ℝ] Spinor)
    {a : Spinor →L[ℝ] Spinor} (h : ∀ q : ℍ, Commute a (Spinor.scalar q)) :
    ((Spinor.spin s * f).arrowCongr (Spinor.spin s * f)).symm a =
      (f.arrowCongr f).symm a := by
  ext v : 1
  change f.symm ((Spinor.spin s).symm (a (Spinor.spin s (f v)))) = f.symm (a (f v))
  congr 1
  rw [ContinuousLinearEquiv.symm_apply_eq, Spinor.spin_def, Spinor.spin_def]
  exact DFunLike.congr_fun (h s).eq (f v)

private lemma conj_chiral (k : SpinGaugeGroup)
    {a : Spinor →L[ℝ] Spinor} (h : ∀ q : ℍ, Commute a (Spinor.scalar q)) :
    ((SpinGaugeGroup.neg k).arrowCongr (SpinGaugeGroup.neg k)).symm a =
      ((SpinGaugeGroup.pos k).arrowCongr (SpinGaugeGroup.pos k)).symm a := by
  obtain ⟨x, rfl⟩ := SpinGaugeGroup.proj_surjective k
  rw [SpinGaugeGroup.neg_proj, SpinGaugeGroup.pos_proj, conj_spin _ _ h, conj_spin _ _ h]

lemma conj_chiral_commute (k : SpinGaugeGroup)
    {a : Spinor →L[ℝ] Spinor} (h : ∀ q : ℍ, Commute a (Spinor.scalar q)) (q : ℍ) :
    Commute (((SpinGaugeGroup.pos k).arrowCongr (SpinGaugeGroup.pos k)).symm a) (Spinor.scalar q) := by
  obtain ⟨x, rfl⟩ := SpinGaugeGroup.proj_surjective k
  rw [SpinGaugeGroup.pos_proj, conj_spin _ _ h]
  apply ContinuousLinearMap.ext; intro v
  change (Spinor.gauge x.2).symm (a (Spinor.gauge x.2 (Spinor.scalar q v))) =
    Spinor.scalar q ((Spinor.gauge x.2).symm (a (Spinor.gauge x.2 v)))
  rw [ContinuousLinearEquiv.symm_apply_eq, Spinor.gauge_scalar, Spinor.gauge_scalar,
    ContinuousLinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (h q).eq _

end Chiral

variable {X : Type}

/-- Operator on outputs. -/
@[expose] def outputAction : (X → SymbolAction) →* (X → EquationFiber →L[ℝ] EquationFiber) where
  toFun p x := (DualityComponents.mapL (p x).1).prodMap (p x).2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma outputAction_sectionAction {u : X → SpinGaugeGroup} {x : X}
    (hr : SpinGaugeGroup.rot (u x) = 1) :
    outputAction (sectionAction u) x = (SpinGaugeGroup.out (u x)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; intro w
  change (DualityComponents.mapL (SpinGaugeGroup.adGauge (u x)).toContinuousLinearMap w.1, SpinGaugeGroup.pos (u x) w.2) = SpinGaugeGroup.out (u x) w
  rw [SpinGaugeGroup.out_apply, SpinGaugeGroup.pos_of_rot_eq_one hr, SpinGaugeGroup.neg_of_rot_eq_one hr,
    SpinGaugeGroup.selfDual_apply, DualityComponents.rotMap_apply]
  simp [hr]

variable [TopologicalSpace X] [Space X] {B : Bundle X SpinGaugeGroup} {p : X → SymbolAction}

lemma IsSymbolSymmetry.minus (hp : IsSymbolSymmetry B p) :
    (B.negativeSpinors.hom B.negativeSpinors).SmoothSection ⊤ (fun x => (p x).2) :=
  fun x => Bundle.smoothSectionWithin_of_coord (hp.plus x).smoothWithin (fun y => conj_chiral (B.frame x y) (hp.comm y))

private lemma smooth_sd :
    ((B.gaugeAlgebraBundle.hom B.gaugeAlgebraBundle).hom (B.selfDualForms.hom B.selfDualForms)).SmoothSection ⊤ (fun _ => DualityComponents.mapL) := by
  intro x
  apply Bundle.smoothSectionWithin_intertwiner₂
  intro y a w
  let k := B.frame x y
  change DualityComponents.mapL (((SpinGaugeGroup.adGauge k).arrowCongr (SpinGaugeGroup.adGauge k)) a) (SpinGaugeGroup.selfDual k w) =
    SpinGaugeGroup.selfDual k (DualityComponents.mapL a w)
  rw [SpinGaugeGroup.selfDual_apply, DualityComponents.rotMap_apply, DualityComponents.rotMap_apply, ← DualityComponents.mapL_rot]
  ext i : 1
  simp [ContinuousLinearEquiv.arrowCongr_apply]

lemma IsSymbolSymmetry.out_smooth (hp : IsSymbolSymmetry B p) :
    (B.equationTarget.hom B.equationTarget).SmoothSection ⊤ (outputAction p) :=
  (smooth_sd.clm_apply hp.ga).clm_prodMap hp.minus

variable {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator on configuration differences. -/
@[expose] def configurationAction : (X → SymbolAction) →* (X → ConfigurationFiber X →L[ℝ] ConfigurationFiber X) where
  toFun p x := (ContinuousLinearMap.compL ℝ (TangentFiber X) GaugeAlgebra GaugeAlgebra (p x).1).prodMap (p x).2
  map_one' := rfl
  map_mul' _ _ := rfl

lemma IsSymbolSymmetry.config_smooth (hp : IsSymbolSymmetry B p) :
    (B.configDifferences.hom B.configDifferences).SmoothSection ⊤ (configurationAction p) :=
  ((Bundle.smoothSection_compL (tangentBundle X) B.gaugeAlgebraBundle B.gaugeAlgebraBundle).clm_apply hp.ga).clm_prodMap hp.plus

end
end Yamabe.Index.GaugeSign

end OAI
