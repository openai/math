module

public import OAI.Optimization.Langlands.Thermal.Price
public import OAI.Optimization.Langlands.Thermal.Transfer

/-!
# Posterior envelopes and collision
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

namespace Pulse

open Probability.Langlands

variable (s : Pulse P W)

theorem at_rect (h : T.Bounded) {x} (hx : s.Rect x) :
    s.Pair T x = rk x * T.mean := by
  obtain ⟨r, n, b⟩ := h.exists_inRange
  rw [Pair, layer_eq n (b.mapScore s.e), ← Score.pair_ind_top, layer_eq n b]
  unfold Rect at hx
  simp only [RankHom.ge_mapScore, hx, top_inf_eq, P.norm, integral_const_mul]
  ring

theorem pair_inc (h : T.Bounded) (g : T'.Bounded) (e : T ≤ T') {x y} (l : x ≤ y) :
    s.Pair T y - s.Pair T x ≤ s.Pair T' y - s.Pair T' x := by
  have i := (h.mapScore s.e).l2.l1
  have j := (g.mapScore s.e).l2.l1
  unfold Pair
  rw [← Score.mean_slice i l, ← Score.mean_slice j l]
  exact Score.mean_monotone (i.slice l) (j.slice l)
    (fun t => RankIcc.cut_mono l (s.e.mapScore_mono e t))

theorem pair_cap (h : T.Bounded) (I : Cell W) (ha : s.Rect I.a) (hb : s.Rect I.b)
    (x : I.sub) (z) :
    s.Pair T x.1 - s.Pair T I.a - z * (rk x.1 - rk I.a)
      ≤ I.mass * callPayoff T.law z := by
  have hz := Score.bounded_constant (L := P.L) z
  have g := h.inf hz
  have l := s.pair_inc g h inf_le_left x.2.2
  have m := s.pair_inc g hz inf_le_right x.2.1
  have k (y) : s.Pair (Score.constant z) y = z * rk y := by simp [Pair]
  rw [k, k, s.at_rect g ha, Score.mean_inf_eq h.l2.l1] at m
  rw [s.at_rect g hb, Score.mean_inf_eq h.l2.l1, s.at_rect h hb] at l
  rw [Cell.mass, s.at_rect h ha]
  linarith

theorem pair_pool (B : Tail P) (I : Cell W) (ha : s.Rect I.a) (hb : s.Rect I.b)
    (x : I.sub) (z) :
    I.post.av (fun i => s.Pair (B.B i) x.1)
      - z * (rk x.1 - rk I.a) + I.mass * min z 0 ≤ I.mass * B.pool I.post z := by
  let f i := s.Pair (B.B i) x.1
  have k (i j) : (1/2)*f i + (1/2)*f j - z * (rk x.1 - rk I.a) + I.mass * min z 0 ≤
      I.mass * cash (B.half i j) z := by
    have h (i) := ((B.bounded i).mapScore s.e).l2.scale' (1/2)
    have g : (1/2)*f i + (1/2)*f j ≤ s.Pair (B.half i j) x.1 := by
      have g := Score.pair_ind_add_le (h i).l1 (h j).l1 x.1
      rw [Score.scale_pair _ _ (by norm_num), Score.scale_pair _ _ (by norm_num)] at g
      simpa [f, Pair, Tail.half] using g
    have p := s.pair_cap (B.half_bounded i j) I ha hb x z
    rw [s.at_rect (B.half_bounded i j) ha, (B.half_mint i j).mean] at p
    unfold cash
    linarith
  have e := I.post.mono fun i => I.post.mono (k i)
  simp only [Votes.add, Votes.sub, Votes.const, Votes.mul] at e
  rw [← add_mul, add_halves, one_mul] at e
  exact e

end Pulse

namespace Cell
variable (I : Cell W)

def onCut (y : W.K) : I.sub :=
  ⟨I.a ⊔ (I.b ⊓ y), le_sup_left, sup_le I.ok inf_le_left⟩

theorem crop (y) : I.a ⊓ (I.b ⊓ y) = I.a ⊓ y := by
  rw [← inf_assoc, inf_eq_left.mpr I.ok]

theorem span (y) : rk (I.onCut y).1 - rk I.a = rk (I.b ⊓ y) - rk (I.a ⊓ y) := by
  have e := rk_sup_add_rk_inf I.a (I.b ⊓ y)
  rw [I.crop] at e
  dsimp [onCut]
  linarith

theorem miss {δ} (st : I.Stable δ) (i y) :
    |(W.ν (some i) (I.b ⊓ y) - W.ν (some i) (I.a ⊓ y)) / C.N -
      I.post.w i * (rk (I.b ⊓ y) - rk (I.a ⊓ y))| ≤ δ := by
  have e : W.ν (some i) (I.b ⊓ y) - W.ν (some i) (I.a ⊓ y) =
      W.ν (some i) (I.onCut y).1 - W.ν (some i) I.a := by
    have e := W.valuation (some i) I.a (I.b ⊓ y)
    rw [I.crop] at e
    dsimp [onCut]
    linarith
  rw [e, ← I.span, mul_comm]
  exact st (I.onCut y) i

end Cell

namespace Pulse
variable (s : Pulse P W)

/-- On a cell, conditional leg pairing costs essentially
the posterior weight times ordinary pairing. -/
theorem q_price (I : Cell W) {δ} (st : I.Stable δ) (i y)
    (h : T.InRange (-P.b) P.b) :
    (s.q P.b (some i) T (I.b ⊓ y) - s.q P.b (some i) T (I.a ⊓ y)) / C.N ≤
      I.post.w i * (s.Pair T (I.b ⊓ y) - s.Pair T (I.a ⊓ y)) + 3*P.b*δ := by
  unfold Pair
  rw [← s.q_root P.bpos.le h, ← s.q_root P.bpos.le h]
  let u := I.b ⊓ y
  let v := I.a ⊓ y
  have k (l x) := s.q_integrable l T x P.b
  have k₁ := ((k (some i) u).sub (k (some i) v)).div_const (C.N:ℝ)
  have k₂ := ((k none u).sub (k none v)).const_mul (I.post.w i)
  have l := integral_mono (k₁.sub k₂) (integrable_const δ) (fun z => by
    dsimp [u, v]
    rw [W.root, W.root, inf_assoc, inf_assoc]
    exact (abs_le.mp (I.miss st i _)).2)
  simp only [Pi.sub_apply] at l k₁ k₂
  rw [integral_sub k₁ k₂, integral_div, integral_const_mul, integral_sub (k _ _) (k _ _),
    integral_sub (k _ _) (k _ _), setIntegral_const, Real.volume_real_Icc,
    max_eq_left (by linarith [P.bpos]), smul_eq_mul] at l
  have e := mul_le_mul_of_nonneg_left (abs_le.mp (I.miss st i y)).1 P.bpos.le
  unfold q
  simp only [W.root] at l ⊢
  simp only [div_eq_mul_inv] at e l ⊢
  linarith only [e, l]

theorem pack (I : Cell W) (ha : s.Rect I.a) (y) (h : T.Bounded) (m : T.mean = 0) :
    s.Pair T (I.b ⊓ y) - s.Pair T (I.a ⊓ y) ≤ s.Pair T (I.onCut y).1 := by
  have k : Supermodular (s.Pair T) :=
    Score.supermodular_pair_ind (h.mapScore s.e).l2.l1
  have e := k I.a (I.b ⊓ y)
  rw [I.crop, s.at_rect h ha, m] at e
  dsimp [Cell.onCut]
  linarith

theorem envelope (B : Tail P) (I : Cell W) (ha : s.Rect I.a) (hb : s.Rect I.b)
    {δ} (st : I.Stable δ) (y z) :
    s.baseline B (I.b ⊓ y) - s.baseline B (I.a ⊓ y) -
      z * (rk (I.b ⊓ y) - rk (I.a ⊓ y)) + I.mass * min z 0 ≤
     I.mass * B.pool I.post z + (C.N * (3*P.b)) * δ := by
  have h : s.baseline B (I.b ⊓ y) - s.baseline B (I.a ⊓ y) ≤
      I.post.av (fun i => s.Pair (B.B i) (I.onCut y).1) + C.N*(3*P.b*δ) := by
    unfold baseline Votes.av
    have e : (C.N:ℝ)*(3*P.b*δ) = ∑ _ : C.Index, 3*P.b*δ := by simp [Climate.Index]
    rw [← Finset.expect_sub_distrib, av_eq, e, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (s.q_price I st i y (B.range i)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (s.pack I ha y (B.bounded i) (B.mean i)) (I.post.nn i)) le_rfl)
  rw [← I.span]
  linarith [s.pair_pool B I ha hb (I.onCut y) z]

theorem floor (B : Tail P) : s.baseline B ⊥ = 0 := by
  simp [baseline, q, W.bot]

theorem veil (B : Tail P) (D : Band W) (rect : ∀ j, s.Rect (D.u j)) {δ}
    (st : D.Stable δ) (y z) :
    s.baseline B y - z * rk y + min z 0 ≤
      D.m.av (fun j => B.pool (D.v j) z) + (C.N * (3*P.b)) * δ := by
  obtain ⟨f, h, t⟩ := st
  have l := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    s.envelope B (D.cell j) (rect _) (rect _) (t j) y z
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    D.telescope (fun x => s.baseline B (x ⊓ y)), ← Finset.mul_sum,
    D.telescope (fun x => rk (x ⊓ y)), ← Finset.sum_mul, D.normalized,
    Finset.sum_add_distrib, ← Finset.mul_sum] at l
  simp only [top_inf_eq, bot_inf_eq, s.floor, rk_bot, sub_zero, one_mul] at l
  have b := P.bpos
  exact l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))

end Pulse

theorem collisionTheorem : CollisionTheorem.{u} := by
  intro C P g
  have b := P.bpos
  let k := volume.real P.box * (C.N * (3*P.b))
  have l : 0 < k + 1 := by unfold k; positivity
  let δ := C.η 12 / (k+1)
  have h : 0 < δ := div_pos (C.ηpos _) l
  obtain ⟨W, s, D, m, q, t, r⟩ := P.stableBand g h
  refine s.collision q D.m D.v D.total (D.mixed m) ?_ (s.veil P.back D r t)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show k ≤ k+1 by linarith) h.le).trans_eq
    (mul_div_cancel₀ _ l.ne')

end OAI.Optimization.Langlands.Thermal

