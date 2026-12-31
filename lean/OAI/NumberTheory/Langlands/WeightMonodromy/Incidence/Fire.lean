module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Spill
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Fuel
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Expense
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Propagation by collisions

Given a supply of low rays (at one or several places, for each high
vertex), how much do they let us observe of the high side? Essentially
the sum of their raw credits, capped at each vertex's nominal mass,
assuming detection on the high side.

* First, one low ray can contribute a depth roughly w · exp(upper
  endpoint of vertex) · log(p), where w is its order.
* Use all these **bids** on each vertex. Also buy extra observations
  (at stake place) covering any shortfall to a full schedule. Crucially
  these are bought **once**, not once per step!
* Propagate, attempting to observe the high side at increasing orders,
  through the tank depths at every vertex. At each step the low rays and
  previous observations give (by reverse collision) our bid depths.
  So only a small gap is charged for that step, by `HighScene.spill`.
  Integrate the charge. The propagation takes more steps if some order w
  is very small; mesh count and number of different depths do not appear
  in the bound.

See the graph theorem for Frobenius incidence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {L : Type}

namespace Scale

/-- Propagation step size. -/
def pace (s : Scale) (U : Side L) : ℝ :=
  (U.highOrd s.H)^3 * exp U.I.hi / (s.τ * s.vol)

private lemma chain {p d x : ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hz : f 0 ≤ 0)
    (step : ∀ ⦃i j⦄, 0 ≤ i → i ≤ j → j ≤ x → j - i ≤ p → f j ≤ f i + d) :
    f x ≤ (x / p + 1) * d := by
  have hn (n : ℕ) : f (min x (n * p)) ≤ n * d := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, min_eq_right hx] using hz
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
      refine (step (le_min hx (by positivity)) ?_ (min_le_left ..) ?_).trans
        (add_le_add ih le_rfl)
      · exact min_le_min le_rfl (le_add_of_nonneg_right hp.le)
      · rw [sub_le_iff_le_add', ← min_add_add_right]
        exact min_le_min (le_add_of_nonneg_right hp.le) le_rfl
  have h := hn ⌈x / p⌉₊
  rw [min_eq_left ((div_le_iff₀ hp).mp (Nat.le_ceil _))] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hx hp.le)).le hd)

private lemma High.propagate [Finite L] {s : Scale} {U : Side L}
    (g : s.High U) (h : s.Valid)
    {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ U.highOrd s.H)
    {f : ℝ → ℝ} (hz : f 0 ≤ 0)
    (step : ∀ ⦃i j⦄, 0 ≤ i → i ≤ j → j ≤ x → j - i ≤ s.pace U →
      f j ≤ f i + s.drip U) :
    f x ≤ s.price := by
  have hu := g.highOrd_pos h.H_pos
  have hp : 0 < s.pace U := div_pos (mul_pos (pow_pos hu _) (exp_pos _))
    (mul_pos h.τ_pos h.vol_pos)
  refine (chain hp (h.drip_nonneg _) hx hz step).trans ?_
  rw [add_mul, one_mul, ← add_halves s.price]
  apply add_le_add
  · growth unfold [pace, drip, localFee, price]
      [hx, hxu, hu, h.large_1000, h.τ_pos, h.vol_pos]
  · growth unfold [drip, localFee, price]
      [g.fit, hu, h.large_1000, h.τ_pos, h.vol_pos]

end Scale

variable {V A G κ : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (anchor : V) (x : A → ℝ) (a : V → ℝ)
variable (U : Meshed L κ) (δ : ℝ)

/-- Context for one run of propagation. -/
structure Fire (Y : Sb (D.box x a)) (w : U.Vert → V → ℝ) : Prop
    extends scene : HighScene D W lab P anchor x a U where
  lower : P.τ ≤ δ
  upper : δ ≤ 1 / 16
  fine_mesh : U.Fine δ
  supply : Supply D W x a lab P U δ Y w

namespace Fire

variable {D W lab P anchor x a U δ} {Y : Sb (D.box x a)} {w : U.Vert → V → ℝ}

/-- Last order in propagation. -/
def finish (_ : Fire D W lab P anchor x a U δ Y w) : ℝ :=
  (1 - 2 * δ) * U.highOrd P.H

def bid (_ : Fire D W lab P anchor x a U δ Y w) (i : U.Vert) : V → ℝ :=
  (1 - 2 * δ) • (fun v => raw W U i v (w i v))

/-- Target of propagation, as a function of order. -/
def heat [Fintype κ] (_ : Fire D W lab P anchor x a U δ Y w)
    (j : ℝ) : Sb (D.box x a) :=
  univ.sup (vertex D W x a lab j U (P.tank anchor))

variable (h : Fire D W lab P anchor x a U δ Y w)
include h

lemma δ_pos : 0 < δ := h.τ_pos.trans_le h.lower

lemma factor_pos : 0 < 1 - 2 * δ := by linarith only [h.upper]

lemma log_pos {v} (hv : v ∈ P.active) : 0 < W.L v := by
  rw [← h.logs _ hv]
  exact h.logP_pos v hv

lemma bid_nonneg (i) : 0 ≤ h.bid i := by
  intro v
  change 0 ≤ (1 - 2 * δ) * raw W U i v (w i v)
  rcases h.supply i v with hz|f
  · simp [raw, hz]
  · exact mul_nonneg h.factor_pos.le (mul_nonneg
      (mul_nonneg f.pos.le (exp_pos _).le) (h.log_pos f.active).le)

lemma fuel {i v} (hp : 0 < h.bid i v) : Fuel D W x a lab P U δ i v Y (w i v) := by
  rcases h.supply i v with hz|f
  · simp [bid, raw, hz] at hp
  · exact f

lemma pace_le {i v} (hp : 0 < h.bid i v) :
    P.pace U.toSide ≤ δ * w i v := by
  have f := h.fuel hp
  calc
    _ ≤ P.τ * w i v := (div_le_iff₀ (mul_pos h.τ_pos h.vol_pos)).mpr
      (f.large.trans_eq (by ring))
    _ ≤ _ := mul_le_mul_of_nonneg_right h.lower f.pos.le

variable [Finite L]

lemma finish_pos : 0 < h.finish := mul_pos h.factor_pos h.u_pos

lemma finish_le : h.finish ≤ U.highOrd P.H :=
  mul_le_of_le_one_left h.u_pos.le (by linarith only [h.δ_pos])

private lemma bid_window {i v} (hp : 0 < h.bid i v) :
    (1 - δ) * raw W U i v (U.highOrd P.H) ∈ Set.Icc (h.bid i v) (P.taps v) := by
  have f := h.fuel hp
  have hw : w i v ≤ U.highOrd P.H :=
    f.small.trans (mul_le_of_le_one_left h.u_pos.le (by linarith only [h.upper]))
  have he := (h.log_pos f.active).le
  have hd := h.factor_pos
  have hu := h.u_pos
  have := f.pos
  constructor
  · change (1 - 2 * δ) * raw W U i v (w i v) ≤ _
    have hle : 1 - 2 * δ ≤ 1 - δ := by linarith only [h.δ_pos]
    have := hd.le.trans hle
    unfold raw
    gcongr
  · apply le_trans (mul_le_of_le_one_left (by unfold raw; positivity)
      (by linarith only [h.δ_pos]))
    rw [raw, ← h.logs _ f.active]
    exact h.reach h.high ((h.neat.seg_le i).2.trans h.neat.hi) f.active

lemma bid_le (i) : h.bid i ≤ P.taps := by
  intro v
  rcases le_or_gt (h.bid i v) 0 with hn|hp
  · exact hn.trans (P.taps_nonneg v)
  · exact (h.bid_window hp).1.trans (h.bid_window hp).2

omit h in
private lemma decay {δ a b : ℝ} (hd : δ ≤ 1) (hab : b - a ≤ δ) :
    (1 - 2 * δ) * exp b ≤ (1 - δ) * exp a := by
  have hx : 1 - δ ≤ exp (a-b) :=
    (le_trans (by linarith only [hab]) (add_one_le_exp (a-b)))
  calc
    _ ≤ ((1 - δ) * (1 - δ)) * exp b :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ]) (exp_pos _).le
    _ ≤ ((1 - δ) * exp (a-b)) * exp b := by
      have := sub_nonneg.mpr hd
      gcongr
    _ = _ := by rw [mul_assoc, ← exp_add, sub_add_cancel]

omit [Finite L] in
private lemma buys {i v} (hp : 0 < h.bid i v)
    {b j} (step : j - b ≤ P.pace U.toSide) :
    h.bid i v ≤ (w i v - (j-b)) * (exp (U.seg i).lo * W.L v) := by
  have f := h.fuel hp
  calc
    h.bid i v = w i v * ((1 - 2 * δ) * exp (U.seg i).hi) * W.L v := by
      change (1 - 2 * δ) * raw W U i v (w i v) = _
      rw [raw]; ring

    _ ≤ w i v * ((1 - δ) * exp (U.seg i).lo) * W.L v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (decay (by linarith only [h.upper]) (h.fine_mesh.seg_span i)) f.pos.le)
        (h.log_pos f.active).le
    _ ≤ _ := by
      rw [← mul_assoc (w i v), mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_pos (exp_pos _) (h.log_pos f.active)).le
      linarith only [step.trans (h.pace_le hp)]

variable [Fintype κ]

lemma purchase {b j} (hb : 0 ≤ b) (hle : b ≤ j) (hfin : j ≤ h.finish)
    (step : j - b ≤ P.pace U.toSide) (i : U.Vert) :
    vertex D W x a lab j U (h.bid i) i ≤ Y ⊔ h.heat b := by
  refine h.diagram.row_le h.x_pos.le ?_
  intro v hp
  have f := h.fuel hp
  have hw : j - b ≤ w i v := step.trans ((h.pace_le hp).trans
    (mul_le_of_le_one_left f.pos.le (by linarith only [h.upper])))
  have ha : w i v + b ≤ (1 - δ) * U.highOrd P.H := by
    rw [finish] at hfin
    linarith only [f.small, hle.trans hfin]
  refine (h.diagram.ray_reverse (h.ordinary f.active) h.x_pos.le hb hle hw
    (short_shift (h.short i) _ _) (h.short i) predPair (h.bid_window hp).1 ?_ ?_).trans
      (sup_le_sup f.pred ?_)
  · rw [h.left_mask h.neat.good]
    exact h.buys hp step
  · rw [h.right_mask h.neat.good]
    apply le_trans (mul_le_mul_of_nonneg_right ha
      (mul_nonneg (exp_pos _).le (h.log_pos f.active).le))
    rw [raw]
    exact le_of_eq (by ring)
  · refine (h.diagram.ray_depth h.x_pos.le
      ((h.bid_window hp).2.trans (h.taps_le anchor v))).trans ?_
    exact le_sup_of_le (mem_univ i) (ray_le_row v _)

omit [Fintype κ] in
/-- Extra depths at stake place. -/
lemma extra (i : U.Vert) :
    ∃ t : V → ℝ, 0 ≤ t ∧ t ≤ P.stake anchor ∧
      P.d ≤ W.dot (t + h.bid i) ∧
      U.breadth (U.highOrd P.H) i * W.dot t =
        U.highMass P.vol i -
          (1 - 2 * δ) * min (U.highMass P.vol i) (allowance W P U w i) := by
  let z := W.dot fun v => raw W U i v (w i v)
  have hz : W.dot (h.bid i) = (1 - 2 * δ) * z := W.dot_smul ..
  have hz0 : 0 ≤ z :=
    nonneg_of_mul_nonneg_right (hz ▸ W.dot_nonneg h.scene.stage.pos (h.bid_nonneg i))
      h.factor_pos
  have hc : 0 ≤ min P.d z := le_min h.d_pos.le hz0
  have hd := mul_nonneg h.factor_pos.le hc
  have hd' : (1 - 2 * δ) * min P.d z ≤ P.d :=
    (mul_le_of_le_one_left hc (by linarith only [h.δ_pos])).trans (min_le_left ..)
  obtain ⟨t, ht, ht', he⟩ := W.trim h.stake.nonneg (sub_nonneg.mpr hd')
    ((sub_le_self _ hd).trans h.dot_stake.ge)
  refine ⟨t,ht,ht',?_,?_⟩
  · rw [W.dot_add, he, hz]
    exact (sub_add_cancel _ _).ge.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (min_le_right ..) h.factor_pos.le))

  · rw [he, h.neat.highMass_eq, mul_comm P.d, allowance,
      ← mul_min_of_nonneg _ _ (h.neat.breadth_nonneg h.u_pos.le i)]
    unfold z
    ring

omit [Finite L] [Fintype κ] in
lemma extra_bid {i} {t} (ht : 0 ≤ t) (hs : t ≤ P.stake anchor) :
    t + h.bid i = t ⊔ h.bid i := by
  ext v
  rw [Pi.sup_apply, Pi.add_apply]
  rcases (h.bid_nonneg i v).eq_or_lt with hz|hp
  · rw [sup_eq_left.mpr (hz.ge.trans (ht v)), ← hz]
    exact add_zero _
  have hv : v ≠ anchor :=
    fun he => h.anchor_excluded (he ▸ (h.fuel hp).active)
  have ht0 : t v = 0 := le_antisymm ((hs v).trans (Route.stake_away hv).le) (ht v)
  change 0 < _ at hp
  rw [ht0, sup_eq_right.mpr hp.le, zero_add]

def basket (_ : Fire D W lab P anchor x a U δ Y w)
    (t : U.Vert → V → ℝ) : Sb (D.box x a) :=
  Y ⊔ univ.sup fun i => vertex D W x a lab (U.highOrd P.H) U (t i) i

omit [Finite L] in
private lemma cold (Z : Sb (D.box x a)) : gap (h.heat 0) Z ≤ 0 := by
  apply le_trans (gap_anti_right (bot_le (a := Z)) _)
  rw [gap_of_ge bot_le, Sb.rk_bot, sub_zero]
  apply le_trans ((isRank_rk (Sb.rk_bot _)).finset_sup_le ..)
  refine sum_nonpos fun i _ => ?_
  refine (h.diagram.row_rank le_rfl (h.short i) h.tank.nonneg).trans ?_
  simp [mass]

lemma spill_fire [Finite G] [Nonempty G]
    {t : U.Vert → V → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hs : ∀ i, t i ≤ P.stake anchor)
    (hd : ∀ i, P.d ≤ W.dot (t i + h.bid i)) :
    gap (h.heat h.finish) (h.basket t) ≤ P.price := by
  refine h.high.propagate h.toValid h.finish_pos.le h.finish_le
    (f := fun j => gap (h.heat j) (h.basket t)) (h.cold _) ?_
  intro b j hb hle hfin step
  rw [← sub_le_iff_le_add']
  apply le_trans (gap_sub_le ..)
  have hj := hb.trans hle
  have hj' := hfin.trans h.finish_le
  have g := h.scene.spill h.tank
    (fun i => add_nonneg (ht i) (h.bid_nonneg i))
    (fun i => add_le_add (hs i) (h.bid_le i))
    hd hj hj'
  refine (gap_anti_right ?_ _).trans g

  refine Finset.sup_le fun i _ => ?_
  rw [h.extra_bid (ht i) (hs i), vertex, h.diagram.row_sup h.x_pos.le]
  refine _root_.sup_le ?_ ?_
  · exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le (mem_univ i)
      (h.diagram.row_mono h.x_pos.le hj hj' le_rfl (h.short i) le_rfl)))
  · exact (h.purchase hb hle hfin step i).trans
      (_root_.sup_le (le_sup_of_le_right le_sup_left) le_sup_left)

variable [Finite G]

lemma tail : gap (core D W lab P anchor x a U) (h.heat h.finish) ≤ 2 * δ * P.vol := by
  unfold core heat
  apply le_trans (gap_finset_sup_sup_le ..)
  calc
    _ ≤ ∑ i : U.Vert, (U.breadth (U.highOrd P.H) i * P.d -
        U.breadth h.finish i * P.d) := by
      refine sum_le_sum fun i _ => ?_
      refine (gap_anti_right (h.diagram.row_depth h.x_pos.le (P.stake_le _)) _).trans ?_
      refine (h.diagram.row_gap h.x_pos.le h.finish_pos.le h.finish_le le_rfl
        (h.short i) h.stake.nonneg le_rfl).trans ?_
      rw [h.dot_stake, h.mass_mask h.neat.good, h.mass_mask h.neat.good]
    _ = 2 * δ * P.vol := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul,
        h.neat.sum_breadth, h.neat.sum_breadth, finish,
        mul_assoc (1 - 2 * δ), h.high.highOrd_mul_horiz, Scale.vol]
      ring

variable [Nonempty G]

lemma burn {loss} (hl : P.vol - loss ≤ rk (core D W lab P anchor x a U)) :
    (∑ i, min (U.highMass P.vol i) (allowance W P U w i)) ≤
      rk Y + (loss + 4 * δ * P.vol + P.price) := by
  set s := ∑ i, min (U.highMass P.vol i) (allowance W P U w i)
  have hs : s ≤ P.vol := (sum_le_sum (fun i _ => min_le_left _ _)).trans_eq
    (h.neat.sum_highMass P.vol)
  choose t ht ht' hd he using h.extra
  have hr : rk (h.basket t) ≤ rk Y + (P.vol - (1 - 2 * δ) * s) := by
    have r := isRank_rk (Sb.rk_bot (D.box x a))
    refine (r.sup_le ..).trans (add_le_add le_rfl ?_)
    conv_rhs => lhs; rw [← h.neat.sum_highMass P.vol]
    unfold s
    rw [mul_sum, ← sum_sub_distrib]
    refine (r.finset_sup_le ..).trans (sum_le_sum (fun i _ => ?_))
    rw [← he i, ← h.mass_mask h.neat.good]
    exact h.diagram.row_rank h.u_pos.le (h.short i) (ht i)
  let C' := core D W lab P anchor x a U
  have hgap : gap C' (h.basket t) ≤ 2 * δ * P.vol + P.price :=
    (gap_triangle ..).trans (add_le_add h.tail (h.spill_fire ht ht' hd))
  rw [gap_eq] at hgap
  have hm : P.vol - loss ≤ rk (C' ⊔ h.basket t) := hl.trans (rk_mono le_sup_left)
  linarith only [hm, hgap, hr, mul_le_mul_of_nonneg_left hs h.δ_pos.le]

end Fire

variable {D W lab P anchor x a U δ}

/-- Detection on the high side propagates to an erasure inequality
on any supply of low rays. -/
theorem HighScene.burns
    [Finite L] [Finite G] [Nonempty G] [Fintype κ]
    (h : HighScene D W lab P anchor x a U)
    (hd : P.τ ≤ δ) (hd' : δ ≤ 1 / 16) (hf : U.Fine δ)
    {loss} (hl : P.vol - loss ≤ rk (core D W lab P anchor x a U)) :
    Burns D W x a lab P U δ (loss + 4 * δ * P.vol + P.price) :=
  fun _ _ hy => Fire.burn ⟨h,hd,hd',hf,hy⟩ hl

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
