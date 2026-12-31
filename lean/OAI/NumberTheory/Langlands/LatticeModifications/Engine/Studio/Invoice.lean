module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Studio.Firing
import OAI.Analysis.Langlands.Growth.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pricing to within truncation error

Only absolute bills incur errors; no approximation of secant slopes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Rates

variable {g : Bounds} {pair run : Bool} {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℝ}
namespace Studio

variable (S : Studio g pair run ι u)
local notation "T" => g.tree pair run

open Finset FieldSetup Digit Pie

def logbook (L : ℕ) (x : S.v.Reads) :=
  ∑ i, (S.v.slab i).length * ∑ l, (S.v.gear l).partialScore S.v.lever g.q (x i l) L

lemma logbook_zero (x) : S.logbook 0 x = 0 := by simp [logbook, Gear.partialScore]

lemma logbook_one (x) : S.logbook 1 x = S.v.initial x := by
  unfold logbook Control.initial
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (S.v.lever.rise 0)]
  simp [Gear.partialScore, Lever.power, mul_sum]

private lemma base_record {L} (hL : L ≤ (T).N) (x : Lane pair → Tape g.b ℕ) :
    record S.base.1 L x = exp (-S.z.root) * S.v.T *
      ∑ l, (S.v.gear l).partialScore S.v.lever g.q (x l) L := by
  rw [record, edges_sum_short _ hL, sum_comm]
  simp only [Gear.partialScore, Gear.trial, mul_sum]
  refine sum_congr rfl fun l _ => sum_congr rfl fun n _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun j _ => ?_
  dsimp [edgeAt, base, amp, breeze, Lever.power]
  rw [w.prop]
  ring

lemma lines_base {L} (hL : L ≤ (T).N) (r) :
    S.lines L S.base (S.tariff r) - S.lines L S.base S.target =
      exp (-S.z.root) * S.v.T * (S.logbook L S.v.goal - S.logbook L (S.v.reads r)) := by
  simp only [lines, logbook, ← sum_sub_distrib]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [score, score, S.base_record hL, S.base_record hL]
  dsimp only [tariff, target, Control.reads]
  ring

variable {S} {X : Lane pair → Traj g.p ι} {t : ℝ} {r : S.v.Records}
  {y : (g.tree pair run).Row → Sheet g.p ι}

private lemma unary_tint (hp : pair = false) (F : S.v.Cell → (T).Tariff)
    (h : ∀ i, (F i).normal = S.v.rank i) {L} (hL : 1 ≤ L) :
    S.lines L S.tint F = S.lines 1 S.base F := by
  refine sum_congr rfl fun i _ => ?_
  rw [score, score, h, (S.hv.unary hp).2, Nat.cast_zero, mul_zero, mul_zero]
  rw [tint, narrow, record_cut S.base.1 hL]

variable (S)

private lemma length (i) : 0 ≤ (S.v.slab i).length := S.hv.cover.nonneg _

private lemma mass (i) : 0 ≤ (S.v.slab i).mass :=
  sub_nonneg.mpr (exp_le_exp.mpr (sub_nonneg.mp (S.length i)))

private lemma length_sum : ∑ i, (S.v.slab i).length ≤ g.W := by
  have h := (S.hv.cover.totals (f := fun _ => 1) 0 (fun _ => 1) (fun _ => 0) (by simp)).eq.symm.trans
    (Totals.const _ _).eq
  simp only [mul_one, mul_zero, add_zero] at h
  rw [h]
  apply le_trans _ g.clears.2.2
  rw [← exp_logP]
  linarith [add_one_le_exp (logP g.p)]

private lemma mass_bound (i) :
    (S.v.slab i).mass ≤ (S.v.slab i).length * exp (S.v.slab i).stop := by
  unfold Slab.mass Slab.length
  generalize (S.v.slab i).start = a
  generalize (S.v.slab i).stop = b
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
  rw [← exp_add, sub_add_cancel] at h
  linarith only [h]

private lemma mass_sum : ∑ i, (S.v.slab i).mass ≤ g.W * g.K := by
  apply le_trans _ (mul_le_mul_of_nonneg_right S.length_sum g.K_pos.le)
  rw [sum_mul]
  exact sum_le_sum fun i _ => (S.mass_bound i).trans
    (mul_le_mul_of_nonneg_left (S.hv.stop _) (S.length _))

private lemma compare {z Z : ℝ} (hz : 0 ≤ z) (f : S.v.Cell → ℝ)
    (hn : ∀ i, 0 ≤ f i) (ht : ∑ i, f i ≤ Z)
    (x y : S.v.Cell → Lane pair → ℝ) (h : ∀ i l, |x i l - y i l| ≤ z) :
    |∑ i, f i * ∑ l, x i l - ∑ i, f i * ∑ l, y i l| ≤ Z * (2*z) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn _), ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    ((sum_le_sum fun l _ => h i l).trans ?_)) (hn _)
  rw [sum_const, card_univ, nsmul_eq_mul, card_lane]
  exact mul_le_mul_of_nonneg_right (by split <;> norm_num) hz

private lemma index_gap (x : S.v.Reads) (hx : ∀ i l w j, (x i l w j:ℝ) ≤ g.K) :
    |S.logbook g.N x - S.v.index g.q x| ≤ (g.B^12)⁻¹ := by
  apply le_trans (S.compare _ _ S.length S.length_sum _ _
    (fun i l => (S.v.gear l).abs_sub_le S.v.lever (by linarith [g.wide']) g.K_pos.le (hx i l) g.N))
  · rw [one_div, inv_pow]
    growth [g.slack, g.coins, S.rise 0, g.decays]
  · have := zero_le_one.trans (S.rise 0).1
    positivity

private def dues (r : S.v.Records) :=
  ∑ i, (S.v.slab i).mass * ∑ l, tally g.q (T).N ((r i).loss l)

private lemma excise_eq (r) :
    S.excise (T).N r = (T).loads g.q (T).N * S.v.loss r + S.dues r := by
  rw [excise, Control.loss, mul_sum, dues, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  dsimp only [cost, tariff]
  ring

def targetFee (t : ℝ) (r : S.v.Records) :=
  S.excise (T).N r + t * S.v.T * (S.logbook (T).N S.v.goal - S.logbook (T).N (S.v.reads r))

variable {S}

section

variable (h : S.v.Quote g.D g.K g.R run X t r) (ht : t ∈ Set.Icc 1 g.B)
include h ht

private lemma loss_bound : S.v.loss r ∈ Set.Icc 0 (g.W * (t * S.v.G)) := by
  rw [Control.loss]
  have htg := mul_nonneg (zero_le_one.trans ht.1) S.hv.range.1
  refine ⟨sum_nonneg fun i _ => mul_nonneg (S.mass i) (h.audit i).normal.1, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right S.length_sum htg)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨a, b⟩ := (h.audit i).normal
  apply le_trans (mul_le_mul_of_nonneg_right (S.mass_bound _) a)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left b (S.length _)

private lemma loadError :
    |(T).loads g.q (T).N * S.v.loss r - load g.b g.q pair run * S.v.loss r| ≤ u/g.B^8 := by
  obtain ⟨a, b⟩ := loss_bound h ht
  obtain ⟨c, d⟩ := g.loads_gap pair run
  rw [abs_sub_comm, ← sub_mul, abs_mul, abs_of_nonneg c, abs_of_nonneg a]
  refine (mul_le_mul d b a (by positivity)).trans ?_
  rw [inv_pow]
  growth [g.slack, S.funds, g.decays, ht.1, ht.2]

private lemma duesError (run' : run = true) :
    |S.dues r - S.v.insertion r| ≤ u/g.B^8 := by
  have eq : (T).N = g.N := ite_eq_left run'
  rw [abs_sub_comm, dues, eq]
  apply le_trans (S.compare _ _ S.mass S.mass_sum _ _
    (fun i l => (h.audit i).tally run' l g.N))
  · rw [inv_pow]
    growth [g.coins, g.slack, S.funds, g.decays, ht.1, ht.2]
  · have := zero_le_one.trans ht.1
    have := S.T_pos
    positivity

private lemma logsError (run' : run = true) :
    |t * S.v.T * (S.logbook (T).N S.v.goal - S.logbook (T).N (S.v.reads r)) -
     t * S.v.T * (S.v.index g.q S.v.goal - S.v.index g.q (S.v.reads r))| ≤ u/g.B^8 := by
  have tp := mul_nonneg (zero_le_one.trans ht.1) S.T_pos.le
  have eq : (T).N = g.N := ite_eq_left run'
  rw [eq, ← mul_sub, abs_mul, abs_of_nonneg tp, sub_sub_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (S.index_gap _ (S.hv.goal run')) (S.index_gap (S.v.reads r)
      (fun i => (h.audit i).read run')))) tp)
  growth [g.slack, S.funds, ht.1, ht.2]

lemma invoice :
    |S.targetFee t r - S.v.wage g.q run t r| ≤ u / g.B^4 := by
  rw [targetFee, S.excise_eq, Control.wage]
  by_cases run' : run = true
  · rw [ite_eq_left run', ← add_assoc (load _ _ _ _ * _), add_sub_add_comm, add_sub_add_comm
      ((T).loads g.q _ * _)]
    exact le_trans ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add (loadError h ht) (duesError h ht run'))) (logsError h ht run')))
      (by growth [S.hu, g.slack])
  · have eq : (T).N = 0 := ite_eq_right run'
    have z : S.dues r = 0 := by rw [dues, eq]; simp [tally]
    rw [ite_eq_right run', z, add_zero, eq, S.logbook_zero, S.logbook_zero, sub_self, mul_zero,
      add_zero, add_zero, ← eq]
    exact (loadError h ht).trans (by growth [S.hu, g.slack])

end

variable [GeoAPI]

lemma Canvas.fee (c : S.Canvas X y)
    (h : S.v.Quote g.D g.K g.R run X t r) (ht : t ∈ Set.Icc 1 g.B) :
    |(Sheet.bill y S.coil.mat (t • temp S.base) - t * S.reading S.base) -
      exp (-S.z.root) * S.v.wage g.q run t r| ≤ exp (-S.z.root) * (u / g.B^4) := by
  rw [←temp_smul, c.full_bill h (S.flame ⟨ht.1, ht.2.trans (by growth [g.slack])⟩),
    S.lines_smul, reading, add_sub_right_comm, ← mul_sub, S.lines_base le_rfl]
  apply le_trans _ (mul_le_mul_of_nonneg_left (invoice h ht) (by positivity))
  conv_rhs =>
    rw [targetFee, ← abs_of_pos (exp_pos (-S.z.root)), ← abs_mul]
  exact le_of_eq (congrArg _ (by ring))

omit [GeoAPI] in
private lemma tip_nonneg (h : S.v.Tip g.D g.K g.s X r) : 0 ≤ S.excise 1 r := by
  refine sum_nonneg fun i _ => mul_nonneg (S.mass i) ?_
  dsimp only [cost, tariff]
  rw [h.normal, mul_zero, zero_add]
  have : 0 < g.q := zoom_pos ..
  exact sum_nonneg fun l _ => sum_nonneg fun n _ => mul_nonneg (by positivity)
    (sum_nonneg fun w _ => sum_nonneg fun j _ => (h.loss i l _ _).1)

lemma Canvas.tip_fee (c : S.Canvas X y) (l : S.z.lit = true)
    (h : S.v.Tip g.D g.K g.s X r) :
    cap g.s ^ 2 * S.reading S.tint + (cap g.s ^ 2 * S.v.T) / (3*g.K) ≤
      Sheet.bill y S.early ((cap g.s^2) • (fun i => if S.z.mark i then temp S.tint i else 0)) := by
  obtain ⟨hp, hr, hj⟩ := S.z.lit_ok l
  have ht := g.tree_one pair run hr
  have eq : ((cap g.s^2) • (fun i => if S.z.mark i then temp S.tint i else 0)) =
      mask 1 (temp ((cap g.s^2) • S.tint)) := by
    funext i
    simp [mask, temp_smul, S.z.mark_iff, l, mul_ite]
  rw [eq, early, ite_eq_left l, c.bill (stamp_tip l h) (S.flame_tip l), S.lines_smul, reading,
    unary_tint hp (S.tariff r) (fun _ => rfl) le_rfl,
    unary_tint hp S.target (fun _ => rfl) ht]
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by positivity) (tip_nonneg h)))
  rw [← le_sub_iff_add_le', ← mul_sub, S.lines_base ht, S.logbook_one, S.logbook_one]
  have ex : 1/3 ≤ exp (-S.z.root) := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (by positivity)]
    norm_num
    exact (exp_le_exp.mpr hj).trans exp_one_lt_three.le
  have x := S.T_pos
  calc
    _ = cap g.s ^ 2 * ((1/3) * S.v.T * (1/g.K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right ex x.le)
      h.edge (by positivity) (by positivity)) (by positivity)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

