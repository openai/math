module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Price
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rectangle
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.RayShrink
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Expense
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Little gain at a high side

A key estimate in this proof: with mesh size ≤ 1/16, given *any*
full observation schedule (depth cost at least degree, separately
on each vertex) within tank depths, we cannot learn much more by
additional affordable observations. All at any fixed order up to
the high order.

Proof:

* Widen keeping hubs unchanged.
* On a patch apply the rectangular principle, with auxiliary
  observations just at the anchor (completely independent) and
  with tank as boost.
* Transfer by shrinking (only a gap estimate need survive).
* Pay for the number of patches.

Errors are small even relative to the standard scale, to allow
many steps in propagation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {V A G L κ : Type} [Fintype V] [Fintype A]

/-- Price of one propagation step. -/
def Scale.drip (s : Scale) (U : Side L) : ℝ :=
  s.R ^ 3 * s.localFee U

lemma Scale.High.drip_le {s : Scale} {U : Side L} (g : s.High U) (h : s.Valid) :
    s.drip U ≤ s.price := by
  growth unfold [drip, price, localFee] [g.fit, h.τ_pos, h.vol_pos, h.one]

lemma Scale.Valid.drip_nonneg {s : Scale} (h : s.Valid) (U : Side L) :
    0 ≤ s.drip U := mul_nonneg (pow_nonneg h.R_pos.le _) (h.localFee_nonneg U)

private lemma Scale.Valid.drip_patches {s : Scale} (h : s.Valid) (U : Side L) :
    (64 * s.R + 1) * (17 * s.localFee U) ≤ s.drip U := by
  rw [drip, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h.localFee_nonneg U)
  growth [h.large]

variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (anchor : V) (x : A → ℝ) (a : V → ℝ) (U : Meshed L κ)

structure HighScene : Prop extends stage : Stage D W lab P anchor where
  width : Restr.width x = P.H
  degree : W.degree a = P.d
  high : P.High U.toSide
  neat : U.Neat P.R

/-- Core high observations: at stake depths. -/
def core [Fintype κ] : Sb (D.box x a) :=
  univ.sup (vertex D W x a lab (U.highOrd P.H) U (P.stake anchor))

namespace HighScene

variable {D W lab P anchor x a U} (h : HighScene D W lab P anchor x a U)
include h

lemma x_pos : 0 < Restr.width x := h.width.symm ▸ h.H_pos

lemma short (i) : W.Short (mask lab U i) :=
  h.neat.short h.toUniformLabels h.span i

lemma degree_pos : 0 < W.degree a := h.degree.symm ▸ h.d_pos

lemma degree_cap : W.degree a ≤ exp (1000 * P.R) :=
  h.degree.le.trans (by linarith only [h.cap_d, h.d_pos])

lemma stake_patch [Finite G] {j : ℝ} {S : Finset U.Vert} {y} (hy : 0 ≤ Restr.width y)
    (hi : SlabInject D W y j S (mask lab U) anchor) :
    rk (S.sup (vertex D W y a lab j U (P.stake anchor))) =
      ∑ i ∈ S, P.d * U.breadth j i := by
  have hi' (v) (hv : 0 < P.stake anchor v) :
      SlabInject D W y j S (mask lab U) v := by
    rcases eq_or_ne v anchor with rfl | hn
    · exact hi
    · rw [Route.stake_away hn] at hv
      exact False.elim (lt_irrefl _ hv)
  refine (h.diagram.row_interp hy h.degree_pos.le h.stake.nonneg
    ((h.dot_stake.trans h.degree.symm).le) hi').trans ?_
  rw [h.dot_stake, mul_comm, mul_sum]
  simp_rw [h.mass_mask h.neat.good]

variable [Finite L]

lemma u_pos : 0 < U.highOrd P.H := h.high.highOrd_pos h.H_pos
lemma wide : Restr.width x ≤ P.wide U.toSide :=
  h.width.le.trans (h.high.le_wide h.toValid)

variable [Finite G] [Nonempty G]

private lemma rect [Fintype κ]
    {y} (hy : Restr.width y = P.wide U.toSide)
    {S : Finset U.Vert} (hp : U.Patch S (1 / 10))
    {j} (hj : 0 ≤ j) (hj' : j ≤ U.highOrd P.H)
    {t} (ht : Paid W P.R t)
    (ht' : P.stake anchor + P.stake anchor + P.tank anchor ≤ t) :
    Rectangle D W y a j S (mask lab U) (fun i => P.d * U.breadth j i)
      (fun _ => P.stake anchor) (P.tank anchor) t (P.localFee U.toSide) := by
  have hy0 := h.x_pos.le.trans (h.wide.trans hy.ge)
  have hi (v) (hv : 0 < P.tank anchor v) : SlabInject D W y j S (mask lab U) v := by
    obtain ⟨ho, hlo, hhi⟩ := h.range hv
    have hv' : 0 < W.L v := (by norm_num : (0:ℝ) < 1/10).trans_le hlo
    exact h.neat.inject h.toUniformLabels h.diagram h.span hy0 hj ho hv'
      ((mul_le_mul hj' hhi hv'.le h.u_pos.le).trans hy.ge) (hp.mono hlo)
  have ha : 0 < P.tank anchor anchor := by
    apply lt_of_lt_of_le _ (P.stake_le anchor anchor)
    rw [Route.stake_at]
    exact div_pos h.d_pos (h.npos _)

  refine {
    valid := h.diagram
    pos := h.pos
    width_nonneg := hy0
    degree := h.degree_pos.le
    order := hj
    short := fun i _ => h.short i
    aux := fun _ _ => h.stake.nonneg
    boost := h.tank.nonneg
    depths := fun _ _ => ht'
    lower := (sub_le_self _ (h.localFee_nonneg _)).trans
      (h.stake_patch hy0 (hi anchor ha)).ge
    fee := ?_
    interp := hi
    upper := ?_
    boosted := ?_
  }
  · simpa only [h.mass_mask h.neat.good, h.dot_stake, mul_comm _ P.d,
      sub_self, max_self, sum_const_zero] using h.localFee_nonneg U.toSide
  · intro s _
    have r := h.meter.high_est h.toValid h.high h.neat hy0 hy.le h.degree_pos.le
      h.degree_cap ht hj hj' s
    rw [h.degree] at r
    exact r
  · intro s _
    have hb : 0 ≤ W.degree (a - P.tank anchor) := by
      rw [W.degree_sub]
      exact add_nonneg h.degree_pos.le (W.dot_nonneg h.pos h.tank.nonneg)
    have r := h.meter.high_est h.toValid h.high h.neat hy0 hy.le hb
      (h.tank.degree_cap h.one (h.degree.le.trans h.d_max)) ht hj hj' s
    apply r.trans
    apply add_le_add _ le_rfl
    refine sum_le_sum fun i _ => ?_
    rw [W.degree_sub, h.degree, add_mul, h.mass_mask h.neat.good, mul_comm (W.dot _)]

variable [Fintype κ]

/-- The gain estimate. -/
lemma spill {t} (ht : Affordable W P.R t)
    {c : U.Vert → V → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hb : ∀ i, c i ≤ P.tank anchor) (hd : ∀ i, P.d ≤ W.dot (c i))
    {j} (hj : 0 ≤ j) (hj' : j ≤ U.highOrd P.H) :
    gap (univ.sup (vertex D W x a lab j U t))
      (univ.sup fun i => vertex D W x a lab j U (c i) i) ≤ P.drip U.toSide := by
  obtain ⟨y,hxy,hy,hub⟩ := W.exists_widen h.spare h.wide
  refine (h.diagram.gap_rows_widen (J := mask lab U) hxy h.x_pos.le hub hj
    (fun i _ => h.short i) (fun _ => t) c).trans ?_
  refine (h.neat.gap_via_patch (m := fun _ => 0)
    (mul_nonneg (show (0:ℝ) ≤ 17 by norm_num) (h.localFee_nonneg U.toSide)) ?_).trans ?_
  swap
  · simpa only [sum_const_zero, zero_add] using h.drip_patches U.toSide
  intro S _ _ hp
  rw [sum_const_zero, zero_add]

  have r := h.rect hy hp hj hj' (h.stake.quadruple h.stake h.tank ht h.one)
    (le_add_of_nonneg_right ht.nonneg)
  have hr := r.full (fun i _ => hc i) (fun i _ => hb i)
    (fun i _ => by
      rw [h.mass_mask h.neat.good, mul_comm]
      exact mul_le_mul_of_nonneg_left (hd i) (h.neat.breadth_nonneg hj i))
  refine (gap_mono_left (sup_mono_fun ?_) _).trans hr
  exact fun _ _ => h.diagram.row_depth r.width_nonneg (le_add_of_nonneg_left
    (add_nonneg (add_nonneg h.stake.nonneg h.stake.nonneg) h.tank.nonneg))

lemma spill_core {t} (ht : Affordable W P.R t) :
    gap (univ.sup (vertex D W x a lab (U.highOrd P.H) U t))
      (core D W lab P anchor x a U) ≤ P.price :=
  (h.spill ht (fun _ => h.stake.nonneg) (fun _ => P.stake_le anchor)
    (fun _ => h.dot_stake.ge) h.u_pos.le le_rfl).trans (h.high.drip_le h.toValid)

/-- Special case: interpolation even before widening, on a whole period. -/
lemma core_period (hp : U.I.span ≤ W.L anchor)
    (hw : U.highOrd P.H * W.L anchor ≤ P.H) :
    rk (core D W lab P anchor x a U) = P.vol := by
  have hi := h.neat.inject h.toUniformLabels h.diagram h.span h.x_pos.le h.u_pos.le
    h.anchor_ord (zero_lt_one.trans_le h.anchor_min) (hw.trans h.width.ge)
    ((h.neat.good.patch univ).mono hp)
  refine (h.stake_patch h.x_pos.le hi).trans ?_
  rw [← mul_sum, h.neat.sum_breadth, h.high.highOrd_mul_horiz, mul_comm]
  rfl

variable {κ' : Type} [Fintype κ'] {U' : Meshed L κ'}

omit [Finite G] [Nonempty G]

private lemma core_le (h' : HighScene D W lab P anchor x a U')
    (he : U.toSide = U'.toSide) :
    core D W lab P anchor x a U ≤ core D W lab P anchor x a U' := by
  refine Finset.sup_le fun i _ => ?_
  refine h.diagram.row_le h.x_pos.le ?_
  intro v hv
  have hv' : v = anchor := by
    by_contra hn
    rw [Route.stake_away hn] at hv
    exact lt_irrefl _ hv
  have hc : mask lab U i ≤ univ.sup (mask lab U') := by
    rw [h'.neat.sup_mask, ← he]
    exact h.neat.mask_le i
  refine h.diagram.ray_cover_le (hv'.symm ▸ h.anchor_ord) h.x_pos.le
    h.u_pos.le (h.short i) hc (fun i _ => h'.short i) ?_
  intro i hi
  rw [he]
  exact le_sup_of_le hi (ray_le_row _ _)


lemma core_eq (h' : HighScene D W lab P anchor x a U')
    (he : U.toSide = U'.toSide) :
    core D W lab P anchor x a U = core D W lab P anchor x a U' :=
  le_antisymm (h.core_le h' he) (h'.core_le h he.symm)

end HighScene

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
