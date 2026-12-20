module
public import OAI.NumberTheory.ShaAV.Metric.API
import OAI.NumberTheory.ShaAV.Metric.Complete
import OAI.NumberTheory.ShaAV.Metric.FirstOrder
import OAI.NumberTheory.ShaAV.Metric.Weight

/-!
# Existence of canonical metrics

We finish the construction in `MetricKit`. The last ingredient is
division by n in the good reduction ball: choose an approximate inverse
a, solve first for multiplication by na via contraction, and multiply
by a.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV

private lemma approx_inv (w : World) [Mist.Ultra w.v] (n : ℕ) (hn : w.v n = 1) :
    ∃ a m : ℕ, n * a = m + 1 ∧ w.v m < 1 := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | @fin p e =>
    have hnd := (World.v_nat_unit e n).mp hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hnd (h.symm ▸ dvd_zero _))
    have hpow := Nat.ModEq.pow_totient (p.property.coprime_iff_not_dvd.mpr hnd).symm
    have ht := Nat.totient_pos.mpr p.property.pos
    have hm := pow_pos hn0 p.val.totient
    refine ⟨n ^ (p.val.totient - 1), n ^ p.val.totient - 1, ?_, ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel ht, Nat.sub_add_cancel hm]
    · have hd := (Nat.modEq_iff_dvd' hm).mp hpow.symm
      refine lt_of_le_of_ne (Mist.Ultra.nat ..) ?_
      exact fun h => (World.v_nat_unit _ _).mp h hd

namespace AV.MetricInput

variable {X : AV} [X.Standard] {w : World}

private lemma surj [Mist.Ultra w.v] (h : X.MetricInput w 1)
    (n : ℕ) (hn : w.v n = 1) (x : X) (hx : X.chord w x 0 < 1) :
    ∃ y, X.chord w y 0 < 1 ∧ n • y = x := by
  obtain ⟨a,m,ha,hm⟩ := approx_inv w n hn
  let r := X.chord w x 0
  let f (y : X) := x - m • y
  have hf y (hy : X.chord w y 0 ≤ r) : X.chord w (f y) 0 ≤ r := by
    have he := X.gap_sub w x (m • y) 0 0
    simp only [sub_zero, h.gap_eq] at he
    exact he.trans (max_le le_rfl ((h.chord_nsmul_zero_le m y).trans hy))
  have hc y z (hy : X.chord w y 0 ≤ r) (hz : X.chord w z 0 ≤ r) :
      X.chord w (f y) (f z) ≤ max (w.v m) r * X.chord w y z := by
    have ed : X.chord w (y-z) 0 = X.chord w y z := by simp [← h.gap_eq]
    have hr : X.chord w (y-z) 0 ≤ r := by
      rw [ed]
      exact (X.chord_triangle_ultra w y 0 z).trans
        (max_le hy ((X.chord_comm ..).le.trans hz))
    rw [X.chord_comm, ← h.gap_eq,
      X.gap_eq w (show f z - f y = m • (y-z) - 0 by unfold f; rw [smul_sub]; abel),
      h.gap_eq]
    mist only [h.chord_nsmul_zero_contraction m (hr.trans_lt hx), ed, hr]
  obtain ⟨y, hy, he⟩ := X.chord_fixedPoint w 0 (X.chord_nonneg ..) hx
    (le_max_of_le_left (w.v.nonneg _)) (max_lt hm hx) f hf hc
  refine ⟨a • y, (h.chord_nsmul_zero_le a y).trans_lt (hy.trans_lt hx), ?_⟩
  rw [← mul_smul, ha, add_smul, one_smul, add_comm]
  exact (sub_eq_iff_eq_add.mp he).symm

private lemma finish {C : ℝ} (h : X.MetricInput w C) :
    ∃ wt, X.MetricLaws w (C ^ 2) wt := by
  obtain ⟨wt, H⟩ := h.exists_dupWeight
  have hC : C ≤ C ^ 2 := by mist only [h.one_le]
  have h1 (h' : C ^ 2 = 1) : X.MetricInput w 1 := by
    simpa only [show C = 1 by mist only [h.one_le, h']] using h
  exact ⟨wt, {
    one_le := h.one_le.trans hC
    pos := H.pos
    zero := H.zero
    upper x := (H.bound x).2.trans hC
    lower x := by mist only [h.one_le, (H.bound x).1]
    normer := H.normer h
    para := H.para h
    const := fun _ _ => H.const h
    dup i d := (h.dup i d).trans hC
    addPoly i j d := (h.addPoly i j d).trans hC
    add x y a b := by mist only [h.add x y a b, hC]
    nsmul := fun h' n hn _ => (h1 h').chord_nsmul_zero n hn
    surj := fun h' => (h1 h').surj
  }⟩

end AV.MetricInput

public instance metricKit : MetricKit where
  exists_laws X _ _ := by
    obtain ⟨c,h⟩ := X.exists_metricInput
    exact ⟨c ^ 2, fun w => (h w).finish⟩

end SAV
