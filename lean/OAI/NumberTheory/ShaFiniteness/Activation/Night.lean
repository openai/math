module

public import OAI.NumberTheory.ShaFiniteness.Activation.Negative

/-! Looking at the separated tower through an eye. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Plate
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}
variable (P : Plate D W s) (v : FinPlace D.K)

theorem enf_deep {d k} (hk : d + s.ram D v.1 ≤ s.lo v.1 k) :
    (P.power v k).Sends (P.enf v) ((P.enf v).down d) := by
  have h := (P.shift_mono v k (P.ram v)).trans <|
    (P.shift_lo v k).trans <|
    ((P.base v).down_anti hk).trans (Tower.Lat.down_mono _ (P.le_enf v))
  rw [P.shift_down] at h
  rw [← P.shift_le]
  simpa [Tower.Lat.down_down] using Tower.Lat.down_mono (-s.ram D v.1) h

def night (full : P.Full) {d : ℝ} (hd : 0 ≤ d) : P.Eye :=
  let k := (d + max (s.ram D v.1) 0 + s.err v.1) * s.b
  have hk : 0 ≤ k := mul_nonneg (add_nonneg (add_nonneg hd (le_max_right _ _))
    (s.err_nonneg _)) s.pos'.le
  { family := P.enf
    v := v
    depth := d
    precision := k
    safe := ⊤
    depth_nn := hd
    precision_nn := hk
    power := P.enf_deep v (by
      rw [s.lo_pos _ hk, le_sub_iff_add_le, le_div_iff₀ s.pos']
      exact mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_right
        (le_max_left _ _) _) _) s.pos'.le)
    sends a := full.enf_maps a.rat v a.integral }

end OAI.NumberTheory.ShaFiniteness.Plate
