module

public import OAI.Yamabe.Polarization.Basic
import OAI.Yamabe.Index.SymmetryOperators
import OAI.Yamabe.Manifolds.Bundle.Tensors

/-!
Polarizations transform by conjugation under changes of frame and bundle isomorphisms.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.Polarization
open Manifolds Monopole Index.GaugeSign
open scoped Quaternion Yamabe.NormedInstances

/-! ## Group action -/

theorem changeFrame_one (p : SymbolAction) : changeFrame 1 p = p := by
  simp [changeFrame_def]

theorem changeFrame_mul (k l : SpinGaugeGroup) (p : SymbolAction) :
    changeFrame (k * l) p = changeFrame k (changeFrame l p) := by
  simp [changeFrame_def, mul_assoc]

theorem changeFrame_inv (k : SpinGaugeGroup) (p : SymbolAction) : changeFrame k⁻¹
    (changeFrame k p) = p := by
  rw [← changeFrame_mul, inv_mul_cancel, changeFrame_one]

theorem changeFrame_inv' (k : SpinGaugeGroup) (p : SymbolAction) : changeFrame k
    (changeFrame k⁻¹ p) = p := by
  rw [← changeFrame_mul, mul_inv_cancel, changeFrame_one]

theorem changeFrame_inv_eq (k : SpinGaugeGroup) (p : SymbolAction) :
    changeFrame k⁻¹ p = (((SpinGaugeGroup.adGauge k).arrowCongr (SpinGaugeGroup.adGauge k)).symm p.1,
      ((SpinGaugeGroup.pos k).arrowCongr (SpinGaugeGroup.pos k)).symm p.2) := by
  simp only [changeFrame_def, fiberAction, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv, map_inv]
  rfl

theorem IsFiberPolarization.changeFrame {p : SymbolAction} (hp : IsFiberPolarization p)
    (k : SpinGaugeGroup) : IsFiberPolarization (changeFrame k p) where
  square := by
    rw [Polarization.changeFrame_def]
    rw [pow_two, mul_assoc (fiberAction k * p), ← mul_assoc (fiberAction k⁻¹),
      ← mul_assoc (fiberAction k⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul,
      ← mul_assoc, mul_assoc (fiberAction k), ← pow_two, hp.square]
    rw [mul_neg_one, neg_mul, ← map_mul, mul_inv_cancel, map_one]
  commutes_with_scalar q := by
    rw [← inv_inv k, changeFrame_inv_eq]
    exact conj_chiral_commute _ hp.commutes_with_scalar q

theorem smooth_changeFrame : Smooth ⊤
    (fun z : SpinGaugeGroup × SymbolAction => changeFrame z.1 z.2) := by
  simp only [changeFrame_def]
  have s : Smooth ⊤ (fun z : SpinGaugeGroup × SymbolAction => z.1) := smooth_fst
  have t : Smooth ⊤ (fun z : SpinGaugeGroup × SymbolAction => z.2) := smooth_snd
  have sg : Smooth ⊤ fiberAction := SpinGaugeGroup.adGauge.smooth.cle_coe.prodMk SpinGaugeGroup.pos.smooth.cle_coe
  have l := sg.comp s
  have r := sg.comp s.ginv
  have ha := (l.fst.clm_comp t.fst).clm_comp r.fst
  have hb := (l.snd.clm_comp t.snd).clm_comp r.snd
  exact ha.prodMk hb

/-! ## Coordinate smoothness -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Space X] [Space Y]

theorem smoothAt_changeFrame {k : X → SpinGaugeGroup} {p : X → SymbolAction} {x : X}
    (hk : SmoothAt ⊤ k x) (hp : SmoothAt ⊤ p x) :
    SmoothAt ⊤ (fun y => changeFrame (k y) (p y)) x := by
  have h := smooth_changeFrame.comp_smoothAt (hk.prodMk hp)
  exact h

namespace IsPolarization

variable {B : Bundle X SpinGaugeGroup} {p : X → SymbolAction}

theorem fiber (hp : IsPolarization B p) (x : X) : IsFiberPolarization (p x) :=
  ⟨hp.square x, hp.comm x⟩

theorem in_frame (hp : IsPolarization B p) (x : X) :
    SmoothAt ⊤ (fun y => changeFrame (B.frame x y)⁻¹ (p y)) x := by
  simp only [changeFrame_inv_eq]
  exact SmoothAt.prodMk (hp.ga x) (hp.plus x)

theorem of_frame (hp : ∀ x, IsFiberPolarization (p x))
    (h : ∀ x, SmoothAt ⊤ (fun y => changeFrame (B.frame x y)⁻¹ (p y)) x) : IsPolarization B p := by
  simp only [changeFrame_inv_eq] at h
  exact {
    ga x := (h x).fst
    plus x := (h x).snd
    comm x := (hp x).commutes_with_scalar
    square x := (hp x).square }

/-- Transport through a bundle pullback. -/
theorem transport (hp : IsPolarization B p) {C : Bundle Y SpinGaugeGroup} {f : Y → X}
    {k : Y → SpinGaugeGroup}
    (hf : Smooth ⊤ f) (hk : (B.pull f).SmoothBundleMap C ⊤ k) :
    IsPolarization C (fun y => changeFrame (k y) (p (f y))) := by
  apply of_frame (fun y => (hp.fiber (f y)).changeFrame (k y))
  intro z
  have hk' : SmoothAt ⊤ (fun y => (C.frame z y)⁻¹ * k y * B.frame (f z) (f y)) z := hk z
  have h := smoothAt_changeFrame hk' ((hp.in_frame (f z)).comp (hf z))
  simp only [Function.comp_apply, changeFrame_mul, changeFrame_inv'] at h
  exact h

end IsPolarization

end Yamabe.Polarization

end

end

end OAI
