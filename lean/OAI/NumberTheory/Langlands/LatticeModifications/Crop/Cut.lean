module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Knife
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime.Bridge
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Proof of the two-ended cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Real

namespace Regime

open Combinatorics.Langlands

variable {Y : Type} [Lattice Y] [Ranked Y] [BT Y]

lemma pay_gap_le (o : Y) (W : ℝ) (x y : Y) :
    gap (pay o W x) (pay o W y) ≤ gap x y := by
  refine (gap_sup₂ ..).trans ?_
  rw [gap_self, add_zero]
  simpa using gap_inf₂ x o y o

variable {m : Micro} {s H R : ℝ} (h : Regime m s H R)
include h

private lemma rung {o z : Y} {E} (e : Ladder m H (4*R) o z E)
    {a b} (ha : |a| ≤ m.M⁻¹) (hb : |b| ≤ m.M⁻¹) (g : a ≤ b) :
    gap (E (s+a)) (E (s+b)) ≤ jig m H * weight m s := by
  have ht : E (s+b) ≤ E (s+a) := e.anti (add_le_add le_rfl g)
  let f := shift o (-(4*R))
  have hf : (4*R) ∈ Set.Icc 0 (4*R) := ⟨mul_nonneg (by norm_num) h.r_pos.le, le_rfl⟩
  have i := gap_meet (E (s+a)) (E (s+b)) f
  rw [inf_eq_right.mpr (e.coupon _).base, inf_eq_right.mpr ht, (e.coupon _).rate hf,
      (e.coupon _).rate hf] at i
  rw [eq_sub_of_add_eq i.symm, ← mul_sub]
  have j := abs_le.mp (h.band ha)
  have k := abs_le.mp (h.band hb)
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 2*m.M ^ (-0.5:ℝ)*weight m s by
    linarith only [j.2,k.1]) hf.1).trans ?_
  growth unfold [jig] [h.data,h.bound,h.r_pos,weight_pos m s]

variable {X : Type} [MetricSpace X] [Zero X] [MetricSpace Y]
  {z y n : X} {b : ℝ} {f : X → Y} {E : ℝ → Y}

private lemma patch (p : Panel f) (e : Ladder m H (4*R) (f 0) (f z) E)
    (c : Readout m H b z y n)
    {a} (ha : |a| ≤ 3*jig m H) {g} (hg : shift (f 0) (-(4*R)) ≤ g) :
    |gap (shift (report m s b (late m H) (f y)) a ⊓ f 0) g - gap (E s) g| ≤
      2*(jig m H * weight m s) := by
  let F := pay (f 0) (4*R) (shift (report m s b (late m H) (f y)) a)
  rw [← gap_floor _ hg, abs_sub_le_iff]
  have ht : 0 ≤ m.M⁻¹ := by positivity
  have hz : |(0 : ℝ)| ≤ m.M⁻¹ := by simpa using ht
  have k : |m.M⁻¹| ≤ m.M⁻¹ := (abs_of_nonneg ht).le
  have t := h.rung e hz k ht
  have w := h.rung e (by rw [abs_neg]; exact k) hz (neg_nonpos.mpr ht)
  rw [add_zero] at t w
  have low {d} (hd : m.M^4*H ≤ d) :
      price (dist y z) d ≤ jig m H * weight m s := by
    apply h.small dist_nonneg
    growth unfold [strike] [h.data,c.2.close,hd]
  constructor
  · refine (sub_le_iff_le_add.mpr (gap_triangle F (E s) g)).trans ?_
    rw [two_mul]
    refine (gap_triangle _ _ _).trans (add_le_add ((gap_anti_right (e.upper _) _).trans
      ((pay_gap_le ..).trans ?_)) w)
    rw [report, shift_shift, gap_shift_left, shift_shift, p.cost]
    apply low
    rw [show -(_+4*R) + -(_+a) = m.M⁻¹ * late m H - 4*R + b - a by unfold strike; ring]
    growth unfold [late,jig] [h.massive,h.height,h.r_pos,h.bound,c.1,ha]
  · refine (sub_le_iff_le_add.mpr (gap_triangle (E s) F g)).trans ?_
    rw [two_mul]
    refine (gap_triangle _ _ _).trans (add_le_add t ((gap_mono_left (e.lower _) _).trans
      ((pay_gap_le ..).trans ?_)))
    rw [report, shift_shift, gap_shift_left, shift_shift, p.cost, dist_comm]
    apply low
    rw [show -(_+b) + a + -_ = m.M⁻¹ * late m H - b + a by unfold strike; ring]
    growth unfold [late,jig] [h.massive,h.height,c.1,ha]

variable [CAT0 X] [BTMetric Y] [BT.Flat Y]

private lemma gate (p : Panel f) (e : Ladder m H (4*R) (f 0) (f z) E)
    (c : Readout m H b z y n) {a} (ha : |a| ≤ 2*jig m H)
    {g} (hg : shift (f 0) (-(2*R)) ≤ g) :
    |gap (shift (report m s b (late m H) (f y)) a ⊓
        report m s b (early m H) (f n)) g - gap (E s) g| ≤
      5*(jig m H * weight m s) := by
  obtain ⟨i,j⟩ := h.switch p c ha
  let P := report m s b (late m H) (f y)
  let δ := jig m H
  have k : δ ≤ 2*R := by growth unfold [jig] [h.massive,h.height,h.width]
  have d : 0 < δ := h.jig_pos
  have hs : δ ∈ Set.Icc 0 (4*R) := ⟨d.le, by linarith only [k,d]⟩
  have floor {u} (hu : -δ ≤ u) :
      shift (f 0) (-(4*R)) ≤ shift g u := by
    refine le_trans ?_ (shift_mono hg le_rfl)
    rw [shift_shift]
    exact shift_mono le_rfl (by linarith only [k,hu])

  have shift_patch {t} (ht : |t| ≤ δ) :
      |gap (shift P a ⊓ shift (f 0) t) g - gap (E s) (shift g (-t))| ≤
        2*(jig m H * weight m s) := by
    rw [← gap_shift_shift _ g (-t), shift_inf, shift_shift, shift_shift,
        add_neg_cancel, shift_zero]
    refine h.patch p e c ?_ (floor (neg_le_neg (abs_le.mp ht).2))
    exact (abs_add_le ..).trans ((add_le_add ha (by rwa [abs_neg])).trans
      (show 2*jig m H + δ ≤ _ from (by unfold δ; linarith only)))
  have r := mul_le_mul_of_nonneg_left h.rate h.jig_pos.le
  rw [abs_sub_le_iff]
  constructor
  · have t := (e.coupon s).lip (floor le_rfl) hs
    rw [shift_shift, neg_add_cancel, shift_zero] at t
    have t' := (abs_sub_le_iff.mp (shift_patch (abs_of_pos d).le)).1
    have tri := (gap_triangle _ _ g).trans (add_le_add i le_rfl)
    unfold δ at t t'; unfold P at t'
    linarith only [r,t,t',tri]
  · have t := (e.coupon s).lip ((shift_mono le_rfl (by linarith only [k,d])).trans hg) hs
    have t' := (abs_sub_le_iff.mp (shift_patch (t := -δ) (by rw [abs_neg, abs_of_pos d]))).2
    rw [neg_neg] at t'
    have tri := (gap_triangle _ _ g).trans (add_le_add j le_rfl)
    unfold δ at t t'; unfold P at t'
    linarith only [r,t,t',tri]

private lemma cut (p : Panel f) (e : Ladder m H (4*R) (f 0) (f z) E)
    (c : Readout m H b z y n)
    {u v : Y} (hu : Near m H u (f y)) (hv : Near m H v (f n)) :
    Spike m s H R (f 0) (E s)
      (report m s b (late m H) u) (report m s b (early m H) v) := by
  intro a g ha hg
  let P : Y → Y := report m s b (late m H)
  let N : Y → Y := report m s b (early m H)
  have exact_probe {x} (hx : |x| ≤ 2*jig m H) :
      |probe (P (f y)) (N (f n)) x g - due m s H - gap (E s) g| ≤
        15*jig m H*weight m s := by
    rw [probe,gap_meet,add_sub_right_comm, add_sub_assoc]
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (b := 10*jig m H*weight m s) ?_ (h.gate p e c hx hg)).trans ?_
    · unfold P N report
      rw [shift_shift, gap_shift_left, shift_shift, p.cost,
        show -(_+b) + -(_+x) = strike m s*(late m H - early m H) - x by ring]
      exact h.bill dist_nonneg c.2.pair hx
    · exact le_of_eq (by ring)
  let d := 4 * microstep m * H
  have hd : 0 ≤ d := by unfold d; have := h.height; positivity
  have up : Near m H (P u) (P (f y)) := hu.move _
  have vp : Near m H (N v) (N (f n)) := hv.move _
  have k := probe_blur up vp (shift_le g (neg_nonpos.mpr hd)) a
  have t := probe_blur up.symm vp.symm (shift_le g (neg_nonpos.mpr hd))
    (a - 2 * (4 * microstep m * H))
  rw [sub_add_cancel] at t
  have l : 2 * (4 * microstep m * H) ≤ jig m H := by
    growth unfold [jig,microstep] [h.massive,h.height]
  have l' : 2*reserve m*d ≤ jig m H * weight m s := by
    rw [mul_right_comm]
    exact mul_le_mul l h.bank (reserve_pos m).le h.jig_pos.le
  rw [abs_le] at ha
  unfold d at hd l'
  change |probe (P u) (N v) a g - _ - _| ≤ _
  rw [abs_le]
  have jp := mul_pos h.jig_pos (weight_pos m s)
  constructor
  · have i := (abs_le.mp (exact_probe (x := a-2*(4*microstep m*H)) (by
      rw [abs_le]; constructor <;> linarith only [ha.1,ha.2,l,hd]))).1
    linarith only [i,l',t,jp]
  · have i := (abs_le.mp (exact_probe (x := a+2*(4*microstep m*H)) (by
      rw [abs_le]; constructor <;> linarith only [ha.1,ha.2,l,hd]))).2
    linarith only [i,l',k,jp]

end Regime

theorem KnifeAPI.proved : KnifeAPI where
  cut h p e c hu hv := Regime.cut h p e c hu hv

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
