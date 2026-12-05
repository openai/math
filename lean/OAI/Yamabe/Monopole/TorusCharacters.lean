module
public import OAI.Yamabe.Monopole.CentralizerCoordinates
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Effective diagonal characters
-/
public noncomputable section
namespace Yamabe.Monopole
open Manifolds
open scoped Topology

namespace CentralizerGroup

theorem lift_sa_diag (x : CentralizerGroup ∅) :
    ∃ f : CentralizerGroup ∅ → DiagonalTorus, SmoothAt ⊤ f x ∧ ∀ᶠ y in 𝓝 x, diag ∅ (f y) = y := by
  let G := CentralizerGroup ∅
  rcases diag_surjective x with ⟨d,hd⟩
  let R : Lie G →L[ℝ] Lie DiagonalTorus := diagLieEquiv.symm
  refine ⟨fun y => d * Lie.exp DiagonalTorus (R (Lie.log G (x⁻¹ * y))), ?_, ?_⟩
  · have h : SmoothAt ⊤ (fun y => Lie.log G (x⁻¹ * y)) x :=
      SmoothWithin.lie_log (smoothAt_const.gmul smoothAt_id) (inv_mul_cancel x)
    exact smoothAt_const.gmul ((Lie.smooth_exp _).comp_smoothAt (h.clm R))
  · have ht : Filter.Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 (1 : G)) := by
      simpa using! ((continuous_const (y := x⁻¹)).mul continuous_id).tendsto x
    filter_upwards [ht.eventually (Lie.exp_log_ee G)] with y hy
    rw [map_mul, hd, SmoothGroupHom.map_exp, show ∀ z, (diag ∅).dLie (R z) = z from
      fun z => by rw [← diagLieEquiv_apply]; exact diagLieEquiv.apply_symm_apply z, hy, mul_inv_cancel_left]

variable {Y : Type*} [TopologicalSpace Y] [Space Y]

theorem smooth_diag_iff {f : CentralizerGroup ∅ → Y} {n} :
    Smooth n f ↔ Smooth n (fun d => f (diag ∅ d)) := by
  refine ⟨fun h => h.comp ((diag ∅).smooth.of_le le_top), fun h x => ?_⟩
  rcases lift_sa_diag x with ⟨g,hg,he⟩
  refine (h.comp_smoothAt (hg.of_le le_top)).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy using congrArg f hy.symm

variable [Group Y] (p : DiagonalTorus →G Y) (h₁ : p DiagonalTorus.k1 = 1) (h₂ : p DiagonalTorus.k2 = 1)
include p h₁ h₂

private theorem exists_descend :
    ∃ q : CentralizerGroup ∅ →G Y, ∀ d, q (diag ∅ d) = p d := by
  let u := (diag ∅).toMonoidHom
  have ker : u.ker ≤ p.toMonoidHom.ker := by
    intro d hd
    have e : DiagonalTorus.gauge d = 1 := congrArg val (show diag ∅ d = 1 from hd)
    change p d = 1
    rcases (DiagonalTorus.gauge_eq_one _).mp e with rfl | rfl | rfl | rfl <;> simp [h₁,h₂]
  let q := u.liftOfSurjective diag_surjective ⟨p.toMonoidHom,ker⟩
  have eq (d) : q (diag ∅ d) = p d :=
    u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv diag_surjective) ⟨_,ker⟩ d
  have hq : Smooth ⊤ q := by
    rw [smooth_diag_iff, show (fun d => q (diag ∅ d)) = p from funext eq]
    exact p.smooth
  exact ⟨⟨q, hq⟩, eq⟩

def descend : CentralizerGroup ∅ →G Y :=
  (exists_descend p h₁ h₂).choose

theorem descend_diag (d) : descend p h₁ h₂ (diag ∅ d) = p d :=
  (exists_descend p h₁ h₂).choose_spec d

end CentralizerGroup

namespace Weight

def tchar (w : Weight) : CentralizerGroup ∅ →G Circle :=
  CentralizerGroup.descend (DiagonalTorus.pairingG w.coeff) w.char_k1 w.char_k2

theorem tchar_diag (w : Weight) (d) : w.tchar (CentralizerGroup.diag ∅ d) = w.char d :=
  CentralizerGroup.descend_diag (DiagonalTorus.pairingG w.coeff) w.char_k1 w.char_k2 d

end Weight

namespace Axis

private theorem ker (a : Axis) (d : DiagonalTorus)
    (hd : ∀ i, d i = 1 ∨ d i = -1) : a.char d = 1 := by
  cases a with
  | inl p =>
    rcases p with ⟨i,h⟩
    rw [char_inl]
    rcases hd i.castSucc with h' | h' <;>
      rw [h'] <;> fin_cases h <;> simp [zpow_ofNat, pow_two]
  | inr u => cases u; exact char_inr d

theorem char_k1 (a : Axis) : a.char DiagonalTorus.k1 = 1 :=
  ker a _ (by intro i; fin_cases i <;> simp [DiagonalTorus.k1])

theorem char_k2 (a : Axis) : a.char DiagonalTorus.k2 = 1 :=
  ker a _ (by intro i; fin_cases i <;> simp [DiagonalTorus.k2])

def tchar (a : Axis) : CentralizerGroup ∅ →G Circle :=
  CentralizerGroup.descend (DiagonalTorus.pairingG a.coeff) a.char_k1 a.char_k2

theorem tchar_diag (a : Axis) (d) : a.tchar (CentralizerGroup.diag ∅ d) = a.char d :=
  CentralizerGroup.descend_diag (DiagonalTorus.pairingG a.coeff) a.char_k1 a.char_k2 d

end Axis
end Yamabe.Monopole

end

end OAI
