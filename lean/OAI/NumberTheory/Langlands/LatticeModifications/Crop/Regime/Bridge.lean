module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime.Band
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Short-switch estimate

We pay against two nearly interchangeable short ends: the reference
and the short-time state, shifted. The latter is close to the former
before shift, but the price for naive replacement could still be too
high compared to leaf mass (or the shift could be large).
We use that we're probing on contact with the *long* state. An
interpolation with it has controlled variance against the other
short end by the CAT inequality with the two moments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime

open Real

variable {m : Micro} {s H R : ℝ} (h : Regime m s H R)
include h

private lemma aerosol {d c e : ℝ} (hd : 0 ≤ d)
    (hv : d^2 ≤ (H/m.M)^2*m.peak^2 + 2*(H/m.M)*c + m.M^(-1.3:ℝ)*H^2)
    (he : |e| ≤ m.M⁻¹*H) :
    price d (strike m s * (H/m.M) + c + jig m H - e) ≤ jig m H * weight m s := by
  apply h.small hd
  let r := m.M/H
  have i : r*(H/m.M) = 1 := by
    have := h.height
    unfold r
    field_simp
  have q : (strike m s / m.peak)^2 = 2*strike m s - m.peak^2 + (s/m.peak)^2 := by
    unfold strike
    field_simp
    ring
  change r^2/2 * _ - r*_ ≤ _
  rw [q]
  have a : (s/m.peak)^2/2 + r*e + r^2/2 * (m.M^(-1.3:ℝ)*H^2) ≤ r*jig m H := by
    growth unfold [jig] [h.data,he]
  linear_combination a + r^2/2 * hv +
    ((r*(H/m.M)+1)*m.peak^2/2 + r*c - strike m s) * i

private abbrev LegScore (m : Micro) (H c d : ℝ) :=
  |d^2 - (late m H ^ 2 * m.peak^2 + 2 * late m H * c)| ≤
    late m H * m.M ^ (-0.7:ℝ) * H

variable {X : Type} [MetricSpace X] {z y n : X} {b : ℝ}

private lemma legs [Zero X] (c : Readout m H b z y n) :
    LegScore m H b (dist y 0) ∧
    LegScore m H (b-(strike m s * early m H + b)) (dist y n) ∧
    dist n 0 ^ 2 ≤ m.M ^ (-1.5:ℝ)*H^2 := by
  refine ⟨c.2.long.trans (by growth unfold [late] [h.data]), ?_, ?_⟩
  · unfold LegScore strike
    apply (abs_sub_le _ _ _).trans
    refine (add_le_add_left c.2.pair _).trans ?_
    rw [show (_-early m H)^2*m.peak^2-(_+_) =
      early m H ^ 2 * m.peak^2 + 2*late m H*s*early m H by ring]
    growth unfold [early,late] [h.data]
  · apply (sub_le_iff_le_add.mp (abs_le.mp c.2.short).2).trans
    growth unfold [early] [h.data,c.1]

variable [CAT0 X]
variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y] [BT.Flat Y]
  {f : X → Y}

private lemma cross (p : Panel f) {u v : X} {c d a}
    (u' : LegScore m H (b-c) (dist y u)) (v' : LegScore m H (b-d) (dist y v))
    (g : dist u v ^ 2 ≤ m.M ^ (-1.5:ℝ)*H^2)
    (ha : |a| ≤ 3 * jig m H) :
    gap (shift (report m s b (late m H) (f y)) a ⊓ shift (f u) (-c))
        (shift (shift (f v) (-d)) (jig m H)) ≤ jig m H * weight m s := by
  have := BT.cat Y
  let t := H/m.M / late m H
  have t0 : 0 < t := div_pos (div_pos h.height m.M_pos) h.late_pos
  have t1 : t < 1 := by growth unfold [late] [h.data]
  have r : H/m.M = t * late m H := (div_mul_cancel₀ _ h.late_pos.ne').symm
  unfold report
  rw [shift_shift, shift_shift]
  apply (gap_mono_left (le_trans (interp_self _ t).symm.le
    (BT.interp_mono inf_le_right inf_le_left t)) _).trans
  rw [BT.interp_shift_shift _ _ t0.le t1.le, ← p.geo _ _ ⟨t0.le,t1.le⟩, gap_shift_left,
    shift_shift, p.cost]
  rw [show -d + jig m H + -(_+_) =
    strike m s*(H/m.M) + (t*b+(1-t)*c-d) + jig m H - t*a by rw [r]; ring]
  refine h.aerosol dist_nonneg ?_ (by growth unfold [late,jig] [h.data,ha])
  apply (dist_interp_sq_le u y v t0.le t1.le).trans
  rw [dist_comm u y, r]
  have i := (abs_le.mp u').1
  have j := (abs_le.mp v').2
  have ht : 0 ≤ 1-t := sub_nonneg.mpr t1.le
  have e : (1-t)*(m.M ^ (-1.5:ℝ)*H^2) +
      (t+t*(1-t))*(late m H * m.M ^ (-0.7:ℝ) * H) ≤ m.M ^ (-1.3:ℝ)*H^2 := by
    growth unfold [late] [h.data]
  linear_combination (1-t)*g + t*j + t*(1-t)*i + e

omit [MetricSpace Y] [BTMetric Y] [BT.Flat Y] [BT Y] h in
private lemma absorb (x y z : Y) : gap (x ⊓ y) (x ⊓ z) = gap (x ⊓ y) z := by
  unfold gap
  rw [← inf_assoc, inf_eq_left.mpr inf_le_left]

lemma switch [Zero X] (p : Panel f) (c : Readout m H b z y n)
    {a} (ha : |a| ≤ 2 * jig m H) :
    let P := shift (report m s b (late m H) (f y)) a
    let N := report m s b (early m H) (f n)
    gap (P ⊓ N) (P ⊓ shift (f 0) (jig m H)) ≤ jig m H * weight m s ∧
    gap (P ⊓ shift (f 0) (-jig m H)) (P ⊓ N) ≤ jig m H * weight m s := by
  obtain ⟨i,j,e⟩ := h.legs c
  rw [← sub_zero b] at i
  constructor <;> rw [absorb]
  · simpa [report] using h.cross p j i e
      (ha.trans (by linarith only [h.jig_pos]))
  · rw [← gap_shift_shift _ _ (jig m H), shift_inf]
    rw [dist_comm] at e
    have k : |a+jig m H| ≤ 3 * jig m H := by
      rw [abs_le] at ha ⊢; constructor <;> linarith only [ha.1, ha.2]
    simpa [report, add_assoc] using h.cross p i j e k

end OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime
