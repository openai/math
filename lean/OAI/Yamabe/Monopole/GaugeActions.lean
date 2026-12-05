module

public import OAI.Yamabe.Monopole.GaugeMomentActions
public import OAI.Yamabe.Monopole.ChiralAction
public import OAI.Yamabe.Monopole.DualityActionLaws

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! Combined equivariance of Clifford multiplication and moment. -/

open Manifolds

namespace Spinor

theorem cliff_gauge (g : GaugeGroup) (x : E4) (v : Spinor) :
    cliff x (gauge g v) = gauge g (cliff x v) := by
  obtain ⟨g, rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, cliff_gaugeLift]

theorem cliff'_gauge (g : GaugeGroup) (x : E4) (v : Spinor) :
    cliff' x (gauge g v) = gauge g (cliff' x v) := by
  obtain ⟨g, rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, cliff'_gaugeLift]

theorem momentB_gauge (g : GaugeGroup) (v w : Spinor) :
    momentB (gauge g v) (gauge g w) = DualityComponents.mapG (GaugeGroup.ad g) (momentB v w) := by
  obtain ⟨g, rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, GaugeGroup.ad_proj, momentB_gaugeLift]

theorem moment_gauge (g : GaugeGroup) (v : Spinor) :
    moment (gauge g v) = DualityComponents.mapG (GaugeGroup.ad g) (moment v) := momentB_gauge ..

end Spinor

namespace SpinGaugeGroup

open Spinor

theorem cliff_pos (g : SpinGaugeGroup) (x : E4) (v : Spinor) :
    cliff (SO4.gl (rot g) x) (pos g v) = neg g (cliff x v) := by
  obtain ⟨⟨s,g⟩,rfl⟩ := proj_surjective g
  rw [rot_proj, pos_proj, neg_proj]
  exact (cliff_spin s x (Spinor.gauge g v)).trans (by rw [cliff_gauge]; rfl)

theorem cliff'_neg (g : SpinGaugeGroup) (x : E4) (v : Spinor) :
    cliff' (SO4.gl (rot g) x) (neg g v) = pos g (cliff' x v) := by
  obtain ⟨⟨s,g⟩,rfl⟩ := proj_surjective g
  rw [rot_proj, neg_proj, pos_proj]
  exact (cliff'_spin s x (Spinor.gauge g v)).trans (by rw [cliff'_gauge]; rfl)

theorem momentB_pos (g : SpinGaugeGroup) (v w : Spinor) :
    momentB (pos g v) (pos g w) = selfDual g (momentB v w) := by
  obtain ⟨⟨s,g⟩,rfl⟩ := proj_surjective g
  rw [pos_proj_apply, pos_proj_apply, momentB_spin, momentB_gauge,
    selfDual_eq, adGauge_proj, rot_proj, DualityComponents.rot_rot,
    DualityComponents.mapG_apply, ← DualityComponents.mapL_spin]
  rfl

theorem moment_pos (g : SpinGaugeGroup) (v : Spinor) :
    moment (pos g v) = selfDual g (moment v) := momentB_pos ..

end SpinGaugeGroup

end Yamabe.Monopole

end

end

end OAI
