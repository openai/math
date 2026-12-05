module
public import OAI.Yamabe.Monopole.ChiralAction

namespace OAI

/-!
# Center action and pointwise stabilizers on spinors
-/

public section
noncomputable section
namespace Yamabe.Monopole
open scoped Yamabe.NormedInstances ComplexConjugate

namespace Spinor

theorem fixed_circle (z : Circle) {v : Spinor} (hv : charged v = 0) :
    gauge (GaugeGroup.circle z) v = v := by
  rw [← tri_add_charged v, hv, add_zero, gauge_circle]
  simp

private theorem zero_of_phase_fixed {a : ℂ} (ha : a ≠ 1) {u : Spinor} (h : a • u = u) : u = 0 :=
  (smul_eq_zero.mp (show (a - 1) • u = 0 from by rw [sub_smul, h, one_smul, sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

theorem fixed_circle_iff {z : Circle} (hz : z ≠ 1) (v : Spinor) :
    gauge (GaugeGroup.circle z) v = v ↔ charged v = 0 := by
  refine ⟨fun h => ?_, fixed_circle z⟩
  have hz' : (z : ℂ) ≠ 1 := fun e => hz (Subtype.ext e)
  have hz'' : conj (z : ℂ) ≠ 1 := by
    intro e
    exact hz' (by simpa using congrArg (starRingEnd ℂ) e)
  rw [gauge_circle] at h
  have hp : plus v = 0 := zero_of_phase_fixed hz' (by simpa using congrArg plus h)
  have hm : minus v = 0 := zero_of_phase_fixed hz'' (by simpa using congrArg minus h)
  rw [← plus_add_minus, hp, hm, zero_add]

theorem fixed_triFlip_iff (v : Spinor) :
    gauge GaugeGroup.triFlip v = v ↔ tri v = 0 := by
  rw [gauge_triFlip]
  constructor
  · intro h
    apply zero_of_phase_fixed (a := -1) (by norm_num)
    rw [neg_smul, one_smul]
    exact add_right_cancel (h.trans (tri_add_charged v).symm)
  · intro h
    simpa [h] using tri_add_charged v

end Spinor

namespace SpinGaugeGroup

theorem pos_circle_fixed (z : Circle) {v : Spinor} (hv : Spinor.charged v = 0) :
    pos (gauge (GaugeGroup.circle z)) v = v := by
  rw [pos_gauge]
  exact Spinor.fixed_circle z hv

theorem pos_circle_fixed_iff {z : Circle} (hz : z ≠ 1) (v : Spinor) :
    pos (gauge (GaugeGroup.circle z)) v = v ↔ Spinor.charged v = 0 := by
  rw [pos_gauge, Spinor.fixed_circle_iff hz]

theorem pos_triFlip_fixed_iff (v : Spinor) :
    pos (gauge GaugeGroup.triFlip) v = v ↔ Spinor.tri v = 0 := by
  rw [pos_gauge, Spinor.fixed_triFlip_iff]

theorem neg_circle_fixed (z : Circle) {v : Spinor} (hv : Spinor.charged v = 0) :
    neg (gauge (GaugeGroup.circle z)) v = v := by
  rw [neg_gauge]
  exact Spinor.fixed_circle z hv

theorem neg_circle_fixed_iff {z : Circle} (hz : z ≠ 1) (v : Spinor) :
    neg (gauge (GaugeGroup.circle z)) v = v ↔ Spinor.charged v = 0 := by
  rw [neg_gauge, Spinor.fixed_circle_iff hz]

theorem neg_triFlip_fixed_iff (v : Spinor) :
    neg (gauge GaugeGroup.triFlip) v = v ↔ Spinor.tri v = 0 := by
  rw [neg_gauge, Spinor.fixed_triFlip_iff]

end SpinGaugeGroup
end Yamabe.Monopole

end

end

end OAI
