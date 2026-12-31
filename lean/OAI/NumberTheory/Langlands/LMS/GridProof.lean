module

public import OAI.NumberTheory.Langlands.LMS.GridAPI
public import OAI.NumberTheory.Langlands.LMS.Recognition
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.LMS.Height.Weave.WeaveTwin
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tangent upper bound by doubling

To upper-bound `d(blend)` by `d(tangent)`, double both factors and pass
to the averages of each input. On the output, this tensors the tangent,
and also the blend up to a midpoint-with-permutation. Certificates
for the adjusted, centered degree of the tangent therefore extend; meanwhile
the adjusted, centered degree of the blend increases. By bi-affinity
the blend-to-tangent distance halves; this makes the residual error of
the certificate bound halve at each doubling. Iterate and take limits.

Part of the height grid rule.
-/

noncomputable section

open OAI.Geometry.Langlands

namespace OAI.NumberTheory.Langlands.LMS.Height.Weave

open _root_.Filter _root_.Topology

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ}
  {G : LMS C} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R}
  (hl : H.Laws) (he : H.Exact)
  {s : Finset I} {A B : Row C}

abbrev tens (z : ∀ i, L i A) (w : ∀ i, L i B) : ∀ i, L i (A * B) :=
  fun i => (L i).mul (z i) (w i)

theorem top_tens (z : ∀ i, L i A) (w : ∀ i, L i B) :
    H.adjTop s (tens z w) = H.adjTop s z + H.adjTop s w := by
  simp only [adjTop, tens, LMS.rk_mul, mul_add, Finset.sum_add_distrib, H.top_mul]
  ring

include hl

theorem bar_act (z : ∀ i, L i A) (e : A.Iso B) (x : G A) :
    H.adjBar s (fun i => (L i).act e (z i)) (G.act e x) = H.adjBar s z x := by
  have h := hl.adj_act s z e (shift 0 1)
  rw [G.act_shift, G.act_zero, hl.adj_shift, hl.adj_shift, hl.adj_zero, hl.adj_zero,
    one_mul, one_mul, zero_add, zero_add, EReal.coe_eq_coe_iff] at h
  rw [adjBar, adjBar, hl.adj_act, G.rk_act, h]

variable [G.Cone]

theorem bar_dilate (z : ∀ i, L i A) (x : G A) {r : ℝ} (hr : 0 ≤ r) :
    H.adjBar s z (dilate r x) = ↑r * H.adjBar s z x := by
  have h := rk_dilate x hr
  rw [G.rk_zero, sub_zero, sub_zero] at h
  rw [adjBar, adjBar, hl.adj_dilate _ _ _ hr, h, mul_assoc, EReal.coe_mul r,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hr) (EReal.coe_ne_top _)]

include he in
theorem bar_twin (z : ∀ i, L i A) (x : G A) :
    H.adjBar s (tens z z) (twin x) = H.adjBar s z x := by
  rw [twin, bar_dilate hl _ _ (by norm_num), hl.adjBar_mul he]
  generalize H.adjBar s z x = a
  induction a
  · rw [EReal.add_bot, EReal.coe_mul_bot_of_pos (by norm_num)]
  · rw [← EReal.coe_add, ← EReal.coe_mul]
    congr 1
    ring
  · rw [EReal.top_add_top, EReal.coe_mul_top_of_pos (by norm_num)]

theorem le_bar_mix (z : ∀ i, L i A) (x : G A) (e : A.Iso A)
    (hz : ∀ i, (L i).act e (z i) = z i) :
    H.adjBar s z x ≤ H.adjBar s z (halfMix x (G.act e x)) := by
  have h := hl.adj_act s z e x
  rw [funext hz] at h
  have hr : rk (halfMix x (G.act e x)) = rk x := by
    have p := pairing_coneAdd_ge x (G.act e x) (shift 0 1)
    have q := pairing_coneAdd_ge x (G.act e x) (shift 0 (-1))
    simp only [pairing_shift_right, pairing_zero, G.rk_zero, G.rk_act] at p q
    have t := rk_dilate (coneAdd x (G.act e x)) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [G.rk_zero] at t
    unfold halfMix
    linarith
  rw [adjBar, adjBar, hr, halfMix, coneAdd, dilate_dilate _ (by norm_num) (by norm_num),
    show (1/2 : ℝ) * 2 = 1 by norm_num, one_dilate]
  apply add_le_add_left
  by_contra! hf
  obtain ⟨a, ha, ha'⟩ := EReal.lt_iff_exists_real_btwn.mp hf
  have h' := hl.adj_concave s z ha'.le (ha'.le.trans h.ge)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1-1/2)*a + 1/2*a = a by ring] at h'
  exact ha.not_ge h'

include he

variable [RecognitionAPI.{u}] [G.Pure]

theorem decay (U : H.Certificates s) (v : Bool) (z : ∀ i, L i A) (w : ∀ i, L i B)
    {x : G A} {y : G B} (hx : windows x) (hy : windows y)
    {b c : ℝ} (h : U.cert (tens z w) (margin v x y) b c) (m : ℕ) :
    H.adjBar s (tens z w) (joint v x y) ≤
      ↑(b + c * (spread x * spread y) * (1/2)^m) := by
  induction m generalizing A B c with
  | zero =>
    obtain ⟨e, d⟩ := joint_moments v hx hy
    rw [pow_zero, mul_one, ← d]
    exact U.bound h _ e
  | succ m ih =>
    let r := tens z w
    let rr := tens r r
    let e := Row.Iso.four A B A B
    have four : tens (tens z z) (tens w w) = fun i => (L i).act e (rr i) :=
      funext fun i => ((L i).act_four ..).symm
    have h' : U.cert (tens (tens z z) (tens w w)) (margin v (twin x) (twin y)) b (2*c) := by
      rw [four, margin_twin v hx hy]
      apply U.act
      have k := U.scale (U.double h) (show (0 : ℝ) < 1/2 by norm_num)
      rw [show 1/2 * (2*b) = b by ring, show c / (1/2) = 2*c by ring] at k
      exact k

    have cost : 2*c * (spread (twin x) * spread (twin y)) * (1/2)^m =
        c * (spread x * spread y) * (1/2)^(m+1) := by
      rw [spread_twin, spread_twin]
      ring
    rw [← cost]
    apply le_trans _ (ih _ _ (twin_mem hx) (twin_mem hy) h')
    rw [four, joint_twin v hx hy, bar_act hl, ← bar_twin hl he (tens z w)]
    exact le_bar_mix hl rr _ _ (fun i => (L i).act_swapLeft ..)

theorem upper (hr : H.Regular) (s : Finset I) (v : Bool) (z : ∀ i, L i A) (w : ∀ i, L i B)
    {x : G A} {y : G B} (hx : windows x) (hy : windows y) :
    H.adj s (tens z w) (joint v x y) ≤ H.adj s (tens z w) (margin v x y) := by
  suffices H.adjBar s (tens z w) (joint v x y) ≤ H.adjBar s (tens z w) (margin v x y) by
    rw [adjBar, adjBar, (joint_moments v hx hy).1] at this
    have h := add_le_add_left this (↑(rk (margin v x y) * H.adjTop s (tens z w)) : EReal)
    rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨U⟩ := hr s
  obtain ⟨c, _, hc⟩ := U.get _ _ hb
  have t : Tendsto (fun m : ℕ => b + c * (spread x * spread y) * (1/2)^m) atTop (𝓝 b) := by
    have t : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (t.const_mul (c * (spread x * spread y))).const_add b
  exact hb'.not_ge (ge_of_tendsto' (EReal.tendsto_coe.mpr t) (decay hl he U v z w hx hy hc))

end OAI.NumberTheory.Langlands.LMS.Height.Weave

/-!
# Grid equality

Pair the upper bounds for intersection and union. The sum has to be sharp
by supermodularity.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Height

open Weave

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ}
  {G : LMS C} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R}
  (hl : H.Laws) (he : H.Exact) (hr : H.Regular)
  {s : Finset I} {A B : Row C}

include hl in
private theorem adj_real (s : Finset I) (z : ∀ i, L i A) {x : G A} (dx : H.d x ≠ ⊥) :
    ∃ a : ℝ, H.adj s z x = a :=
  ⟨_, (EReal.coe_toReal (hl.adj_ne_top s z x) (EReal.add_ne_bot_iff.mpr
    ⟨dx, EReal.coe_ne_bot _⟩)).symm⟩

private theorem squeeze {a b c : EReal} {p q : ℝ}
    (ha : a ≤ p) (hb : b ≤ q) (hc : c ≤ a + b) (eq : c = ↑p + ↑q) :
    a = p ∧ a + b = c :=
  ⟨le_antisymm ha (le_of_not_gt fun h => (eq ▸ hc).not_gt
    ((add_le_add_right hb _).trans_lt (EReal.add_lt_add_right_coe h _))),
   le_antisymm ((add_le_add ha hb).trans_eq eq.symm) hc⟩

section

variable [RecognitionAPI.{u}] [G.Cone] [G.Pure]

include hl he hr

private theorem upper_price (v : Bool) (z : ∀ i, L i A) (w : ∀ i, L i B)
    {x : G A} {y : G B} (hx : windows x) (hy : windows y)
    {a b : ℝ} (ha : H.adj s z x = a) (hb : H.adj s w y = b) :
    H.adj s (tens z w) (joint v x y) ≤
      ↑(coef v (rk y) * a + coef v (rk x) * b +
        if v then rk x * H.adjTop s w + rk y * H.adjTop s z else 0) := by
  apply (upper hl he hr s v z w hx hy).trans_eq
  have h₁ := (coef_mem v (rk_mem hy)).1
  have h₂ := (coef_mem v (rk_mem hx)).1
  have hx' := rk_dilate x h₁
  have hy' := rk_dilate y h₂
  simp only [G.rk_zero, sub_zero] at hx' hy'
  rw [margin, hl.adj_shift, top_tens, hl.adj_mul he, hl.adj_dilate _ _ _ h₁,
    hl.adj_dilate _ _ _ h₂, hx', hy', ha, hb]
  simp only [← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  unfold coef intercept
  split <;> ring

theorem grid_of_laws : H.Grid := by
  intro s A B z w x y hx hy dx dy
  dsimp only
  obtain ⟨a, ha⟩ := adj_real hl s z dx
  obtain ⟨b, hb⟩ := adj_real hl s w dy
  have hx' : windows x := ⟨hx.nonneg, hx.le_one⟩
  have hy' : windows y := ⟨hy.nonneg, hy.le_one⟩
  have u := upper_price hl he hr false z w hx' hy' ha hb
  have v := upper_price hl he hr true z w hx' hy' ha hb
  simp only [joint_lamp _ hx hy, coef, Bool.false_eq_true, ↓reduceIte, add_zero] at u v
  rw [ha, hb, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  apply squeeze u v ((H.adj_supermod s (tens z w) _ _).trans_eq (add_comm ..))
  rw [hl.adj_mul he, hl.adj_mul he, ha, hb, hl.adj_zero, hl.adj_zero, add_zero, zero_add,
    G.rk_zero, G.rk_zero]
  simp only [← EReal.coe_add]
  congr 1
  ring

end

theorem rect_of_grid (hg : H.Grid) : H.Rect := by
  intro A B x y hx hy
  by_cases dx : H.d x = ⊥
  · by_cases y0 : 0 < rk y
    · rw [dx, EReal.coe_mul_bot_of_pos y0, EReal.bot_add]; exact bot_le
    · have e := eq_of_le_of_rk_ge hy.nonneg (by simpa using le_of_not_gt y0)
      have ep : 0 ≤ G.mul x (0 : G B) :=
        G.mul_zero_zero _ _ ▸ G.mul_mono hx.nonneg le_rfl
      rw [← e]
      simp [inf_of_le_right ep, H.d_zero]
  by_cases dy : H.d y = ⊥
  · by_cases x0 : 0 < rk x
    · rw [dy, EReal.coe_mul_bot_of_pos x0, EReal.add_bot]; exact bot_le
    · have e := eq_of_le_of_rk_ge hx.nonneg (by simpa using le_of_not_gt x0)
      have ep : 0 ≤ G.mul (0 : G A) y :=
        G.mul_zero_zero _ _ ▸ G.mul_mono le_rfl hy.nonneg
      rw [← e]
      simp [inf_of_le_left ep, H.d_zero]
  have h := (hg ∅ (fun _ => 0) (fun _ => 0) hx hy dx dy).1
  simp only [adj_empty] at h
  exact h.ge

end OAI.NumberTheory.Langlands.LMS.Height

namespace OAI.NumberTheory.Langlands.LMS

universe u v

theorem haveGrid_of [HaveHeight.{u,v}] [RecognitionAPI.{u}] : HaveGrid.{u,v} where
  grid H he hr := Height.grid_of_laws H.laws he hr
  rect H he hr := Height.rect_of_grid (Height.grid_of_laws H.laws he hr)

end OAI.NumberTheory.Langlands.LMS
