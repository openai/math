module
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.TorusMatterAct
public import OAI.Yamabe.Monopole.TorusMatterTensor
public import OAI.Yamabe.Monopole.SpinorGauge

namespace OAI

/-!
# Diagonal action on Spinor
-/

public section
namespace Yamabe.Monopole.Spinor

theorem gaugeLift_lift (d : DiagonalTorus) (v : Spinor) (w : Weight) :
    gaugeLift (DiagonalTorus.lift d) v w = (w.char d : ℂ) * v w :=
  by rw [gaugeLift_eq, gaugeLift0_lift]

theorem gauge_gauge (d : DiagonalTorus) (v : Spinor) (w : Weight) :
    gauge (DiagonalTorus.gauge d) v w = (w.char d : ℂ) * v w := by
  change gauge (GaugeGroup.proj (DiagonalTorus.lift d)) v w = _
  rw [gauge_proj, gaugeLift_lift]

theorem fixed_gauge_diag (t : TorusAngles) (v : Spinor) :
    gauge (DiagonalTorus.gauge t.diag) v = v ↔ ∀ w ∉ t.res, v w = 0 := by
  constructor
  · intro e w hw
    by_contra hn
    apply hw
    rw [TorusAngles.mem_res_iff]
    apply Circle.ext
    apply mul_right_cancel₀ hn
    rw [← gauge_gauge, e, Circle.coe_one, one_mul]
  · intro h
    ext w : 1
    rw [gauge_gauge]
    by_cases hw : w ∈ t.res
    · rw [TorusAngles.mem_res_iff.mp hw, Circle.coe_one, one_mul]
    · rw [h w hw, mul_zero]

end Yamabe.Monopole.Spinor

end

end OAI
