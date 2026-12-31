module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas.Sides
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat.Pane
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Wagers

/-!
# Calibration endgame

All at one stage, in one book. An output block is 'won' if pairing vs its
positive flag is bounded below (-one leakage cost). If we win enough of the
destination area, the bound vs the whole negative destination becomes
impossible, since the rank left is too small to pair that much.

This accounting is carried out for both rank and power tests here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Challenge

open Langlands

open OpMat Langlands.PageMatrix

variable {R S : Type*} [Ring R] [MetricSpace S] [Zero S]
  (c : Challenge) (P : SplitBook (Matrix c.C.I c.C.I R) S) (x : S)

local notation "dest" => box c.C.dst
local notation "OutMat" => Matrix c.C.Out c.C.Out R

def Won (e : OutMat) : Prop :=
  -c.leak ≤ pairing x (P.pos (dest e))

structure Charged : Prop where
  energy : dist x 0 ^ 2 ≤ c.budget
  neg : c.budget ≤ pairing x (P.neg (zone c.C.dst))

variable [CAT0Cone S]

/- Bookkeeping by gains (rank plus twice the pairing bound). -/
private def Gain (e : OutMat) (g : ℝ) : Prop :=
  g ≤ P.rk (dest e) + 2 * pairing x (P.pos (dest e))

variable {c P x}

private theorem Gain.add {a b : OutMat} {g h : ℝ}
    (ha : Gain c P x a g) (hb : Gain c P x b h) (ho : OrthIdem a b) :
    Gain c P x (a + b) (g + h) := by
  unfold Gain at *
  have h' := ho.map dest
  rw [map_add, P.rk_orth h', P.pos_orth h', pairing_comm]
  rw [pairing_comm] at ha hb
  linear_combination ha + hb + 2 * pairing_coneAdd_ge (P.pos (dest a)) (P.pos (dest b)) x

private theorem Charged.bound {e : OutMat} {g : ℝ}
    (hc : c.Charged P x) (hn : P.Normalized) (hid : IsIdempotentElem e)
    (hg : Gain c P x e g) :
    g + c.budget ≤ 2 * c.P.d ^ 2 := by
  let z : Matrix c.C.I c.C.I R := zone c.C.dst
  have total : P.rk z = 2 * c.P.d ^ 2 := by
    simp [z, P.rk_zone hn, Canvas.Out, Canvas.Ax, Axis, Challenge.C, pow_two]
  have sub : SubIdem (dest e) z := box_sub _ hid
  let y := P.neg (z - dest e)
  have upper : 2 * pairing y x ≤ dist y 0 ^ 2 + dist x 0 ^ 2 := by
    unfold pairing
    linear_combination sq_nonneg (dist y x)
  dsimp only [y] at upper
  rw [P.neg_norm sub.sub.vreg, P.rk_sub sub, total, ← P.neg_sub sub] at upper
  unfold Gain at hg
  have neg : c.budget ≤ pairing x (P.neg z) := hc.neg
  rw [pairing_comm] at hg neg
  linear_combination hg + hc.energy + 2 * neg + upper +
    2 * pairing_coneAdd_ge (P.neg z) (P.pos (dest e)) x

omit [CAT0Cone S] in
private theorem Won.gain {e : OutMat}
    (h : c.Won P x e) {m} (hm : P.rk (dest e) = m) :
    Gain c P x e (m - 2 * c.leak) := by
  unfold Gain
  rw [hm]
  unfold Won at h
  linear_combination 2 * h

omit [CAT0Cone S] in
private theorem Won.band {s : Finset (Fin c.C.d)} {b : Bool} {u : R}
    (h : c.Won P x (box (c.C.out b) (pane s u)))
    (hu : IsIdempotentElem u) {m : ℝ}
    (hm : ∀ i, P.rk (Matrix.single i i u) = m) :
    Gain c P x (box (c.C.out b) (pane s u)) (s.card * c.P.d * m - 2 * c.leak) := by
  apply h.gain
  rw [box_box, rk_pane P _ _ hu hm]

private theorem co_cards (c : Challenge) :
    (c.P.first.coᶜ).card + (c.P.first.co.card : ℝ) = c.P.d := by
  exact_mod_cast (show (c.P.first.coᶜ).card + c.P.first.co.card = c.P.d by simp)

theorem budget_eq (c : Challenge) : c.budget = c.P.d ^ 2 * c.hidden := by
  simp [budget, Canvas.Ax, Axis, Challenge.C, pow_two]

theorem orth_nd {s : Finset (Fin c.C.d)} {b : Bool} (hs : s ⊆ (c.P.sheet b).co)
    {u v : R} (hu : IsIdempotentElem u) (hv : IsIdempotentElem v) :
    OrthIdem (box (c.C.out false) (pane (c.P.first.coᶜ) u)) (box (c.C.out b) (pane s v)) := by
  cases b
  · exact (pane_disjoint (disjoint_compl_left.mono_right hs) hu hv).map _
  · exact c.C.box_opposite (by decide) (pane_idem _ hu) (pane_idem _ hv)

/-- Rank endgame. Suppose in addition to first-side monodromy rows,
we've won rows on one side and rows on the other, both in coinvariants.
If the combined count in coinvariants exceeds all the first coinvariants,
that's too much. -/
theorem Charged.end_rank {b : Bool} {s t : Finset (Fin c.C.d)}
    (hc : c.Charged P x) (hn : P.Normalized) (hr : c.rank = true)
    (hs : s ⊆ (c.P.sheet b).co) (ht : t ⊆ (c.P.sheet (!b)).co)
    (hnd : c.Won P x (box (c.C.out false) (pane (c.P.first.coᶜ) 1)))
    (ha : c.Won P x (box (c.C.out b) (pane s 1)))
    (hb : c.Won P x (box (c.C.out (!b)) (pane t 1)))
    (gap : c.P.first.co.card < s.card + t.card) :
    False := by
  have one : IsIdempotentElem (1 : R) := .one
  have oa := orth_nd hs one one
  have ob := orth_nd ht one one
  have ne : b ≠ (!b) := by cases b <;> decide
  have os := oa.add_left ob (c.C.box_opposite ne (pane_idem _ one) (pane_idem _ one))
  have total := ((hnd.band one hn).add (ha.band one hn) oa).add (hb.band one hn) os
  have bound := hc.bound hn os.add total
  have hid : c.hidden = 1 := by simp [hidden, hr]
  rw [budget_eq, leak, hid] at bound
  have gap' : (c.P.first.co.card : ℝ) + 1 ≤ s.card + t.card := by
    exact_mod_cast (Nat.succ_le_of_lt gap)
  have hd : (3 : ℝ) / 4 < c.P.d := by
    apply lt_of_lt_of_le (by norm_num : (3 : ℝ) / 4 < 1)
    exact_mod_cast c.P.d_pos
  apply lt_irrefl (0 : ℝ)
  linear_combination bound + (c.P.d : ℝ) * gap' - (c.P.d : ℝ) * co_cards c + hd

omit [CAT0Cone S] in
private theorem spareGain (hn : P.Normalized)
    (hs : 0 ≤ pairing x (P.pos (dest (box (c.C.out true) 1)))) :
    Gain c P x (box (c.C.out true) 1) (c.P.d ^ 2) := by
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) hs)
  rw [box_box, ← zone_eq, P.rk_zone hn]
  simp [Canvas.Ax, Axis, Challenge.C, pow_two]

/-- Power endgame. The second side is a free spare. Suppose we've won all
suffix panes on first side (monodromy and coinvariants), plus even one word
worth of prefix on first side. -/
theorem Charged.end_power {u : R} {e : Matrix c.C.Ax c.C.Ax R}
    (hc : c.Charged P x) (hn : P.Normalized) (hr : c.rank = false)
    (hu : IsIdempotentElem u)
    (hm : ∀ i, P.rk (Matrix.single i i u) = 1 - c.ε)
    (sub : SubIdem e (pane c.P.first.co (1-u)))
    (em : P.rk (dest (box (c.C.out false) e)) = c.ε)
    (hs : 0 ≤ pairing x (P.pos (dest (box (c.C.out true) 1))))
    (hnd : c.Won P x (box (c.C.out false) (pane (c.P.first.coᶜ) u)))
    (hco : c.Won P x (box (c.C.out false) (pane c.P.first.co u)))
    (he : c.Won P x (box (c.C.out false) e)) :
    False := by
  have oo := pane_disjoint (s := c.P.first.coᶜ) disjoint_compl_left hu hu
  have oe (s : Finset (Fin c.C.d)) : OrthIdem (pane s u) e :=
    ((pane_orth s _ (SubIdem.one hu).orth).symm.of_sub sub).symm
  have ooe := oo.add_left (oe _) (oe _)
  have first :=
    ((hnd.band hu hm).add (hco.band hu hm) (oo.map _)).add (he.gain em)
      ((oo.map _).add_left ((oe _).map _) ((oe _).map _))
  rw [← map_add, ← map_add] at first
  have both := c.C.box_opposite (by decide : false ≠ true) ooe.add .one
  have bound := hc.bound hn both.add (first.add (spareGain hn hs) both)
  have hid : c.hidden = c.ε := by simp [hidden, hr]
  rw [budget_eq, leak, hid] at bound
  have pos : 0 < c.ε := hid ▸ c.hidden_pos
  apply lt_irrefl (0 : ℝ)
  linear_combination bound - (c.P.d : ℝ) * (1-c.ε) * co_cards c + pos / 4

end Challenge

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
