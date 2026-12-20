module

public import OAI.NumberTheory.ShaFiniteness.Activation.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth


open Param Gauge.Ramp
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Budget

lemma core_actSlot (q : ℚ) : CoreStamp (actSlot q) :=
  ⟨rfl, by rw [actSlot_ell]; norm_num⟩

lemma mark_diff_bound (u : Param) (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    ((mark u N y).val : ℝ) - (mark u N x).val ≤ N * u.L * (y - x) + 1 := by
  have hL := u.L_pos
  set d := (N : ℝ) * u.L * (y - x)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hh : (mark u N y).val ≤ (mark u N x).val + ⌈d⌉₊ := by
    unfold mark
    dsimp only
    rw [← min_add_add_right]
    refine min_le_min (by omega) ?_
    exact Nat.ceil_le.mpr (by
      push_cast
      linarith [Nat.le_ceil (N * u.L * x), Nat.le_ceil d])
  have hh' := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast at hh'
  linarith [Nat.ceil_lt_add_one hd]

section column

variable (u : Param) (q : ℚ) (N : ℕ) [NeZero N] (x : ℝ) (J n : ℕ)

def col (j : Fin J) : ℕ :=
  ⌈n * scale q * ((request u N x (bucketStd N J j)).val / (N : ℝ))⌉₊

lemma elim_thinner (i : Fin (N+1)) :
    (thinner q N i).elim 0 (fun s ↦ s.m n) =
      ⌈n * scale q * (i.val / (N : ℝ))⌉₊ := by
  unfold thinner
  split
  · simp [Stamp.m, thinSlot, mul_assoc]
  · rename_i h
    simp [show i.val = 0 by omega]

lemma col_mono : Monotone (col u q N x J n) := by
  intro i j hij
  unfold col
  apply Nat.ceil_mono
  have hr : request u N x (bucketStd N J i) ≤ request u N x (bucketStd N J j) :=
    monotone_mark _ _ (sub_le_sub_left
      (tilt_strictAnti.antitone (bucketStd_mono hij)) _)
  have := scale_pos q
  gcongr
  exact hr

lemma col_edge (hN : 4 ≤ N) (hx : -(4*C0) < x)
    (j : Fin J) (hj : J ≤ 2 * j.val) : col u q N x J n j = (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ : (0 : ℝ) < J := by exact_mod_cast Fin.pos j
  have hr : -(r0 * j.val / (J : ℝ)) ≤ -(r0/2) := by
    have hj' : (J : ℝ) ≤ 2 * j.val := by exact_mod_cast hj
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hJ]
    unfold r0 C0
    linarith
  have hN'' : r0 / (N : ℝ) ≤ r0/4 :=
    div_le_div_of_nonneg_left (by unfold r0 C0; norm_num) (by norm_num) (by exact_mod_cast hN)
  have ht : 1 ≤ x - tilt N (bucketStd N J j) := by
    linarith [(bucketStd_tilt_bounds N j).2, show 4*C0 + 1 ≤ r0/4 by money]
  have hc : (request u N x (bucketStd N J j)).val = N := by
    unfold request mark
    refine min_eq_left ?_
    rw [← Nat.cast_le (α := ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hN'.le (one_le_mul_of_one_le_of_one_le (by money) ht)
  rw [col, hc, div_self hN'.ne', mul_one]
  rfl
lemma mark_diff_div (i j : Fin J) (h : i ≤ j) :
    (request u N x (bucketStd N J j)).val / (N : ℝ) -
      (request u N x (bucketStd N J i)).val / (N : ℝ) ≤
    u.L * r0 * (j.val - (i.val : ℝ)) / J + (u.L * r0 + 1) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL := u.L_pos
  rw [← sub_div]
  unfold request
  calc
    _ ≤ (N * u.L *
        ((x - tilt N (bucketStd N J j)) - (x - tilt N (bucketStd N J i))) + 1) / N :=
      div_le_div_of_nonneg_right (mark_diff_bound _ _
        (sub_le_sub_left (tilt_strictAnti.antitone (bucketStd_mono h)) _)) hN.le
    _ ≤ (N * u.L * (r0 * (j.val - (i.val : ℝ)) / J + r0/N) + 1) / N := by
      refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
        (by positivity)) le_rfl) hN.le
      rw [mul_sub, sub_div]
      linarith [(bucketStd_tilt_bounds N i).2, (bucketStd_tilt_bounds N j).1]
    _ = _ := by field_simp; ring

lemma col_ramp {α : ℝ} (hα : 0 < α) (hN : u.P ^ (100 * A) ≤ (N : ℝ) * α)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) (hn : 2 ≤ n * scale q * α)
    (i j : Fin J) (h : i ≤ j) :
    (col u q N x J n j : ℝ) - col u q N x J n i ≤
      (j.val - (i.val : ℝ)) + α * (actSlot q).m n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hJ' : (0 : ℝ) < J := by exact_mod_cast Fin.pos i
  have hs := scale_pos q
  have hji : 0 ≤ j.val - (i.val : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h)
  have ha : n * scale q * (u.L * r0) / J ≤ 1 := by
    rw [div_le_one hJ']
    refine le_trans ?_ hJ
    rw [← mul_assoc (n : ℝ) _ (_ ^ 2)]
    exact mul_le_mul_of_nonneg_left (by money) (by positivity)
  have hb : (u.L * r0 + 1) / N ≤ α / 2 := by
    rw [div_le_div_iff₀ hN' (by norm_num), mul_comm α]
    exact le_trans (by money) hN
  have hr : n * scale q ≤ ((actSlot q).m n : ℝ) := Nat.le_ceil _
  let m (l : Fin J) := (request u N x (bucketStd N J l)).val / (N : ℝ)
  calc
    _ ≤ n * scale q * m j + 1 - n * scale q * m i :=
      sub_le_sub (Nat.ceil_lt_add_one (by positivity)).le (Nat.le_ceil _)
    _ = n * scale q * (m j - m i) + 1 := by ring
    _ ≤ n * scale q * (u.L * r0 * (j.val - (i.val : ℝ)) / J +
        (u.L * r0 + 1) / N) + 1 := by
      gcongr
      exact mark_diff_div _ _ _ _ _ _ h
    _ = (n * scale q * (u.L * r0) / J) * (j.val - (i.val : ℝ)) +
        n * scale q * ((u.L * r0 + 1) / N) + 1 := by ring
    _ ≤ 1 * (j.val - (i.val : ℝ)) + n * scale q * (α/2) + 1 := by gcongr
    _ ≤ _ := by linarith only [hn, mul_le_mul_of_nonneg_right hr hα.le]

end column

lemma padding (u : Param) (q : ℚ) (n J : ℕ) (hn : 2 ≤ n * scale q)
    (hJ : n * (scale q * u.L ^ 2) ≤ (J : ℝ)) :
    2 * (actSlot q).m n ≤ J := by
  have hs := scale_pos q
  have hr : ((actSlot q).m n : ℝ) < n * scale q + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [← mul_assoc] at hJ
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left
    (show 4 ≤ u.L ^ 2 by money) (show 0 ≤ n * scale q by positivity)]

namespace Plan

variable {u : Param} {q : ℚ} {D : Script} (p : Plan u D q)

lemma l_eq (x : ℝ) :
    (p.ramp x).l = (★[j := p.g.J, n := D.n](col u q p.N x j n) : HFin p.g.J ⟶ᵢ fixed ℕ) := by
  unfold Gauge.Ramp.l ramp ofRequests
  dsimp only
  standardize
  ext
  exact elim_thinner ..

lemma large : 1 ≺ (D.n : ℝˢ) :=
  Fits.large (S := D.S)

lemma eligible {x : ℝ} (hx : -(4*C0) < x) : (p.ramp x).Eligible := by
  have hα : (0 : ℝˢ) < std (slack D) := std_strictMono (slack_pos _)
  have hs : (0 : ℝˢ) < std (scale q) := std_strictMono (scale_pos _)
  have hn : 2 ≤ (D.n : ℝˢ) * std (scale q) := by trop [large (D := D)]
  have hn' : 2 ≤ (D.n : ℝˢ) * std (scale q) * std (slack D) := by trop [large (D := D)]
  have hJ := p.lo
  have hord : (p.ramp x).order = Square.Slot.m (std (actSlot q)) D.n := rfl
  have hN : 4 ≤ p.N := le_trans (by decide : 4 ≤ 64)
    (Nat.le_of_dvd (NeZero.pos _) p.many)
  refine ⟨core_actSlot q, ?_, p.dvd, ?_, ?_, ?_⟩
  · change 2 * Square.Slot.m (std (actSlot q)) D.n ≤ p.g.J
    standardize with hn hJ
    exact padding u q _ _ hn hJ
  · rw [p.l_eq]
    standardize
    intro i j h
    exact col_mono _ _ _ _ _ _ (show i ≤ j from h)
  · rw [p.l_eq, hord]
    standardize
    intro i
    exact col_edge _ _ _ _ _ _ hN hx i
  · rw [p.l_eq, hord]
    standardize with hα hn' hJ
    exact fun {i j} h ↦ col_ramp _ _ _ _ _ _ hα p.fine hJ hn' i j h

lemma ratio_bounds : 0 ≤ sts ((p.g.J : ℝˢ) / (D.n : ℝˢ)) ∧
    sts ((p.g.J : ℝˢ) / (D.n : ℝˢ)) ≤ 2 * (scale q * u.L ^ 2) := by
  have hn : (0 : ℝˢ) < D.n := by trop [large (D := D)]
  have h₁ : (0 : ℝˢ) ≤ (p.g.J : ℝˢ) / (D.n : ℝˢ) := by trop
  have h₂ : (p.g.J : ℝˢ) / (D.n : ℝˢ) ≤ std (2 * (scale q * u.L ^ 2)) := by
    rw [div_le_iff₀ hn, mul_comm]
    exact p.hi
  have h := has_sts (show (p.g.J : ℝˢ) / (D.n : ℝˢ) ≼ 1 by trop)
  refine ⟨(HasSt.zero.le h).mpr ?_, (h.le (HasSt.of_std _)).mpr ?_⟩ <;> trop

open MeasureTheory


lemma opening {C : ℝ} {f : Fee D → ℝ}
    (hC : 1e30 * C ≤ u.L) (ho : Opening C D f) : p.bill f ≤ 1 := by
  have hC' : C ≤ u.L / 1e30 := by linarith
  rw [bill, div_le_one (by money)]
  have ht : p.ticket f ≤ ∫ _ : ℝ in band, C * sts ((p.g.J : ℝˢ) / D.n) := by
    refine setIntegral_mono_on (p.integrable _) (integrable_const _) measurableSet_Ioc ?_
    exact fun _ hx ↦ ho.ramp _ _ _ (p.eligible hx.1)
  rw [setIntegral_const, smul_eq_mul] at ht
  have hv : volume.real band = 6*C0 := by rw [Real.volume_real_Ioc]; norm_num [C0]
  rw [hv] at ht
  refine le_trans (add_le_add (ho.ordinary (core_actSlot q)) ht) ?_
  rw [actSlot_t]
  refine le_trans (b := u.L/1e30 * scale q +
    6*C0 * ((u.L/1e30) * (2 * (scale q * u.L ^ 2)))) ?_ ?_
  · rcases p.ratio_bounds with ⟨h₁, h₂⟩
    gcongr <;> money
  · money
lemma mesh_large : u.P ^ (100 * A) ≤ p.N :=
  p.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

lemma mesh_small : 1 / (p.N : ℝ) ≤ 1 / u.P ^ (100 * A) :=
  one_div_le_one_div_of_le (pow_pos u.P_pos _) p.mesh_large

end Plan
end Budget
end OAI.NumberTheory.ShaFiniteness
