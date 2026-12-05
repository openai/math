module
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.SpinGaugeAdjointDef
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Monopole.SpinorGaugeLie
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Infinitesimal combined actions
-/

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

private theorem Ad_vertical (k : SpinGaugeGroup) (t : GaugeAlgebra) :
    Lie.Ad SpinGaugeGroup k (0, t) = (0, adGauge k t) := by
  apply Prod.ext
  · have h := rot.dLie_Ad k (0, t)
    rw [dLie_rot] at h
    exact h.trans (map_zero (Lie.Ad SO4 (rot k)))
  · have h := adj.dLie_Ad k (0, t)
    rw [dLie_adj] at h
    exact h

private theorem act_cov (ρ : SpinGaugeGroup →G (Spinor ≃L[ℝ] Spinor))
    (hρ : ∀ t, ρ.dLie (0, t) = Spinor.act t)
    (k : SpinGaugeGroup) (t : GaugeAlgebra) (v : Spinor) :
    Spinor.act (adGauge k t) (ρ k v) = ρ k (Spinor.act t v) := by
  have link (g : SpinGaugeGroup) (u : Spinor) :
      ρ k (ρ g u) = ρ.comp (SmoothGroupHom.conj k) g (ρ k u) := by
    have e : ρ k * ρ g = ρ.comp (SmoothGroupHom.conj k) g * ρ k := by
      rw [SmoothGroupHom.comp_apply, ← map_mul, ← map_mul, SmoothGroupHom.conj_apply, inv_mul_cancel_right]
    exact DFunLike.congr_fun e u
  have h := ρ.dLie_link (ρ.comp (SmoothGroupHom.conj k)) (ρ k).toContinuousLinearMap link (0, t) v
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_conj] at h
  rw [← hρ, ← hρ, ← Ad_vertical]
  exact h

theorem dLie_pos_gauge (t : GaugeAlgebra) : pos.dLie (0, t) = Spinor.act t := by
  have E : pos.comp gauge = Spinor.gauge := SmoothGroupHom.ext pos_gauge
  have h := DFunLike.congr_fun (congrArg SmoothGroupHom.dLie E) t
  rw [SmoothGroupHom.dLie_comp, dLie_gauge, Spinor.dLie_gauge] at h
  exact h

theorem dLie_pos_spin (s : Lie Spin4) :
    pos.dLie (s, 0) = Spinor.scalar (ImaginaryQuaternion.quat s.1) := by
  have E : pos.comp spin = Spinor.spin.comp (SmoothGroupHom.fst _ _) := SmoothGroupHom.ext pos_spin
  have h := DFunLike.congr_fun (congrArg SmoothGroupHom.dLie E) s
  rw [SmoothGroupHom.dLie_comp, dLie_spin, SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_fst] at h
  exact h.trans (Spinor.dLie_spin s.1)

theorem dLie_pos (x : Lie SpinGaugeGroup) :
    pos.dLie x = Spinor.scalar (ImaginaryQuaternion.quat x.1.1) + Spinor.act x.2 := by
  have e : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  calc
    _ = pos.dLie ((x.1, 0) + (0, x.2)) := congrArg pos.dLie e
    _ = _ := by rw [map_add, dLie_pos_spin, dLie_pos_gauge]

theorem act_pos (k : SpinGaugeGroup) (t : GaugeAlgebra) (v : Spinor) :
    Spinor.act (adGauge k t) (pos k v) = pos k (Spinor.act t v) :=
  act_cov pos dLie_pos_gauge k t v

theorem dLie_neg_gauge (t : GaugeAlgebra) : neg.dLie (0, t) = Spinor.act t := by
  have E : neg.comp gauge = Spinor.gauge := SmoothGroupHom.ext neg_gauge
  have h := DFunLike.congr_fun (congrArg SmoothGroupHom.dLie E) t
  rw [SmoothGroupHom.dLie_comp, dLie_gauge, Spinor.dLie_gauge] at h
  exact h

theorem dLie_neg_spin (s : Lie Spin4) :
    neg.dLie (s, 0) = Spinor.scalar (ImaginaryQuaternion.quat s.2) := by
  have E : neg.comp spin = Spinor.spin.comp (SmoothGroupHom.snd _ _) := SmoothGroupHom.ext neg_spin
  have h := DFunLike.congr_fun (congrArg SmoothGroupHom.dLie E) s
  rw [SmoothGroupHom.dLie_comp, dLie_spin, SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_snd] at h
  exact h.trans (Spinor.dLie_spin s.2)

theorem dLie_neg (x : Lie SpinGaugeGroup) :
    neg.dLie x = Spinor.scalar (ImaginaryQuaternion.quat x.1.2) + Spinor.act x.2 := by
  have e : x = (x.1, 0) + (0, x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  calc
    _ = neg.dLie ((x.1, 0) + (0, x.2)) := congrArg neg.dLie e
    _ = _ := by rw [map_add, dLie_neg_spin, dLie_neg_gauge]

theorem act_neg (k : SpinGaugeGroup) (t : GaugeAlgebra) (v : Spinor) :
    Spinor.act (adGauge k t) (neg k v) = neg k (Spinor.act t v) :=
  act_cov neg dLie_neg_gauge k t v

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
