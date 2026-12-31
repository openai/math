module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Optimal
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.Degree.OptCharges

/-!
# Accessing bounded below pieces in a regular model
-/

@[expose] public noncomputable section

open Filter
open scoped Topology NNReal

namespace OAI.NumberTheory.Langlands

namespace Degree
variable {L : Type*} [CompleteLattice L] [Ranked L] (D : Degree L)

def High (x : L) (k : ℝ) : Prop :=
  ∀ y ≤ x, D y + ↑(k * (rk x - rk y)) ≤ D x

variable [CutOK L]

private theorem shift {a b : EReal} {i j k : ℝ} (h : a + i ≤ b + j)
    (e : k + j ≤ i) : a + k ≤ b :=
  (EReal.addLECancellable_coe j).add_le_add_iff_right.mp
    (by rw [add_assoc, ← EReal.coe_add]; exact (add_le_add le_rfl (EReal.coe_le_coe e)).trans h)

theorem high_iff (x : L) (k : ℝ) :
    D.High x k ↔ ↑(D.capacity x (-k)) ≤ D.reward (-k) x := by
  rw [coe_capacity]
  constructor
  · intro h
    refine iSup_le fun y => iSup_le fun hy => ?_
    rw [reward, reward, show -k * rk y = k * (rk x-rk y) + -k * rk x by ring, EReal.coe_add,
      ← add_assoc]
    exact add_le_add (h y hy) le_rfl
  · intro h y hy
    exact shift (le_trans (le_iSup₂_of_le y hy le_rfl) h) (by linarith)

variable [MetricSpace L] [RankMetric L]

theorem exists_high_below (x : L) (hx : D x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ≤ x, dist y x < ε ∧ ∃ k, D.High y k := by
  obtain ⟨d,hd⟩ : ∃ d : ℝ, D x = d :=
    ⟨_,(EReal.coe_toReal (D.ne_top x) hx).symm⟩
  obtain ⟨b,hb⟩ := D.bounded
  obtain ⟨v,hv⟩ := exists_gt (max 0 ((b-d) / ε))
  rw [max_lt_iff, div_lt_iff₀ hε] at hv
  let y := D.topOpt ⊥ x v
  obtain ⟨⟨_,hy⟩,ey⟩ := D.topOpt_mem (bot_le (a := x)) v
  have h (z) (hz : z ≤ x) :
      D z + ↑(v * rk z) ≤ D y + ↑(v * rk y) :=
    (D.reward_le_optVal ⟨bot_le,hz⟩ v).trans_eq ey.symm
  refine ⟨y,hy, ?_, -v, fun z hz => shift (h z (hz.trans hy)) (by linarith)⟩
  have k := (h x le_rfl).trans (add_le_add (hb y) le_rfl)
  rw [hd, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at k
  apply lt_of_mul_lt_mul_left _ hv.1.le
  rw [dist_eq_rdist, rdist_of_le hy]
  linarith

namespace Nudge

variable (n : ℝ≥0) (x y : L)

def ask : Degree L := D + CutTilt.degree [(2*n,x)]

def cost (x y : L) : EReal := D y + ↑(-(n : ℝ) * dist x y)

def point : L := (ask D n x).topOpt ⊥ ⊤ (-n)

theorem reward_ask : (ask D n x).reward (-n) y =
    cost D n x y + ↑((n : ℝ) * rk x) := by
  simp only [reward, ask, cost, dist_eq_rdist, rdist, gap, inf_comm y x, add_apply, CutTilt.degree_apply,
    CutTilt.bonus_cons, CutTilt.bonus_nil, add_zero, NNReal.coe_mul, NNReal.coe_ofNat,
    add_assoc, ← EReal.coe_add]
  congr 2
  ring

theorem max_cost : cost D n x y ≤ cost D n x (point D n x) := by
  have h := ((ask D n x).reward_le_optVal ⟨bot_le (a := y), le_top⟩ (-n)).trans_eq
    ((ask D n x).topOpt_mem bot_le _).2.symm
  rw [reward_ask, reward_ask] at h
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h

theorem le_point (h : cost D n x (point D n x) ≤ cost D n x y) :
    y ≤ point D n x := by
  apply le_topOpt
  refine ⟨⟨bot_le, le_top⟩, ?_⟩
  rw [← ((ask D n x).topOpt_mem bot_le _).2, reward_ask, reward_ask,
    (max_cost D n x y).antisymm h]
  rfl

theorem cost_cancel : AddLECancellable (cost D n x (point D n x)) := by
  have e := max_cost D n x ⊥
  have b : ⊥ < cost D n x ⊥ := by
    rw [cost, Degree.bot, zero_add]; exact EReal.bot_lt_coe _
  rw [← EReal.coe_toReal (show cost D n x _ ≠ ⊤ from
    EReal.add_ne_top (D.ne_top _) (EReal.coe_ne_top _)) (b.trans_le e).ne']
  exact EReal.addLECancellable_coe _

theorem monotone : Monotone (point D n) := by
  intro x y hxy
  let a := point D n x; let b := point D n y
  refine le_sup_left (a := a) (b := b) |>.trans (le_point D n y _ ?_)
  apply (cost_cancel D n x).add_le_add_iff_left.mp
  suffices cost D n x a + cost D n y b ≤
      cost D n y (a ⊔ b) + cost D n x (a ⊓ b) by
    exact this.trans ((add_le_add le_rfl (max_cost ..)).trans_eq (add_comm ..))
  unfold cost
  rw [add_add_add_comm, add_add_add_comm (D (a ⊔ b)), ← EReal.coe_add, ← EReal.coe_add]
  refine add_le_add (D.supermod a b) (EReal.coe_le_coe ?_)
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr n.coe_nonneg)
  simpa only [sup_eq_right.mpr hxy, inf_eq_left.mpr hxy] using dist_sup_add_dist_inf x y a b

theorem high : D.High (point D n x) (-n) := by
  intro y hy
  apply shift (max_cost D n x y)
  rw [← rdist_of_le hy, ← dist_eq_rdist, ← mul_add]
  exact mul_le_mul_of_nonpos_left (by rw [add_comm,dist_comm y]; exact dist_triangle ..)
    (neg_nonpos.mpr n.coe_nonneg)

theorem tendsto_nat (h : Dense {y | D y ≠ ⊥}) :
    Tendsto (fun m : ℕ => point D m x) atTop (𝓝 x) := by
  obtain ⟨c,hc⟩ := D.bounded
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hy,dxy⟩ := Metric.mem_closure_iff.mp (h x) ε hε
  obtain ⟨d,hd⟩ : ∃ d : ℝ, D y = d := ⟨_,(EReal.coe_toReal (D.ne_top y) hy).symm⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((c-d)/(ε-dist x y)))] with n hn
  have k := (max_cost D n x y).trans (add_le_add (hc _) le_rfl)
  rw [cost, hd, NNReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at k
  rw [dist_comm]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith [(div_lt_iff₀ (sub_pos.mpr dxy)).mp hn]

theorem commute (f : L → L) (hf : Function.Surjective f) (hle : ∀ x y, x ≤ y → f x ≤ f y)
    (hd : ∀ x y, dist (f x) (f y) = dist x y) (hD : ∀ x, D (f x) = D x) :
    point D n (f x) = f (point D n x) := by
  obtain ⟨y,e⟩ := hf (point D n (f x))
  have eq (z) : cost D n (f x) (f z) = cost D n x z := by rw [cost,cost,hD,hd]
  apply le_antisymm
  · rw [← e]
    apply hle _ _ (le_point ..)
    rw [← eq, ← eq y, e]; exact max_cost ..
  · apply le_point
    rw [← e, eq, eq]
    exact max_cost ..

end Nudge
end Degree

namespace WireSys.ArithModel

open ArithmeticIntersections

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} [S.Complete]
  (M : S.ArithModel) [M.R.Coherent] {X : C}

open Degree


private theorem cap {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (x : L) (v : ℝ) (t : ℝ≥0) :
    ↑((D.penalize x t).capacity ⊤ v) =
    ⨆ y, D y + ↑(t * rk (x ⊓ y)) - ↑((t - v) * rk y) := by
  rw [coe_capacity]
  refine iSup_congr fun y => ?_
  simp only [le_top, iSup_pos, reward, penalize_apply, gap, inf_comm y x,
    sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  congr 2
  ring

theorem capacity_cut_eq (h : M.Optimized) (x : S.pred X) (v : ℝ) :
    (M.bundle X).degree.capacity (M.cut x) v = (M.degree X).capacity x v := by
  refine tendsto_nhds_unique ((tendsto_capacity_penalize_top ..).congr' ?_)
    (tendsto_capacity_penalize_top ..)
  refine Eventually.of_forall fun t => EReal.coe_injective ?_
  rw [cap,cap]
  have e := h [(t,x)] (t-v)
  simp only [Arith.Bundle.tiltSup, tiltSup, List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero] at e
  exact e

theorem high_cut_iff (h : M.Optimized) (x : S.pred X) (k : ℝ) :
    (M.bundle X).degree.High (M.cut x) k ↔ (M.degree X).High x k := by
  rw [high_iff, high_iff, capacity_cut_eq M h, reward, rk_cut]
  rfl

end WireSys.ArithModel
end OAI.NumberTheory.Langlands
