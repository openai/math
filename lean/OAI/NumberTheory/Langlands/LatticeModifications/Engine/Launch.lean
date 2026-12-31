module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Branch
import OAI.NumberTheory.Langlands.LatticeModifications.RecutLaw
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Launching starters

As in `Starter` (greedy fill), now directly on ideal real rates
so the distribution does not depend on the physical leaf chosen.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Real MeterTree Finset

def Yields (m : Micro) (v : ℝ) : ℝ := m.prob v * exp v

lemma Yields_pos (m : Micro) (v : ℝ) : 0 < Yields m v := by unfold Yields; positivity

positivity_by Yields _ _ using Yields_pos

def Bounds.lag (g : Bounds) {pair run} (x : (g.tree pair run).Pool) : ℝ :=
  (g.tree pair run).level x * log g.q

structure Launch (g : Bounds) (pair run : Bool) (m : Micro) where
  S : Finset ℝ
  wt : S → ℝ
  pos (j) : 0 < wt j
  normal : ∑ j, wt j * exp (-j.val) = 1
  tip : 1/10 ≤ ∑ j, if j.val ≤ 1 then wt j else 0
  range (j : S) : j.val ∈ Set.Icc 0 (g.N:ℝ)
  shifts (j : S) (x : (g.tree pair run).Pool) : j.val + g.lag x ∈ m.recuts
  supply (v : ℝ) :
    ∑ j : S, ∑ x : (g.tree pair run).Pool, (if j.val + g.lag x = v then wt j else 0) ≤
      (1+g.B⁻¹) * load g.b g.q pair run * Yields m v

namespace Launch

open Analysis.Langlands

variable (g : Bounds) (pair run : Bool) (m : Micro)
-- use local notation in declarations only
local notation "T" => g.tree pair run

private structure Picks (S : Finset ℝ) : Prop where
  sub : S ⊆ m.recuts
  range : ∀ j ∈ S, j ∈ Set.Icc 0 (g.N:ℝ)
  shifts : ∀ j ∈ S, ∀ x : (T).Pool, j + g.lag x ∈ m.recuts
  total : 1 - 1/(2*g.B) ≤ ∑ j ∈ S, m.prob j

private lemma picking (h : ∑ x : (T).Pool, m.lost (g.lag x) ≤ 1/(4*g.B)) :
    ∃ S, Picks g pair run m S := by
  let ok (j : ℝ) := j ≤ g.N ∧ ∀ x : (T).Pool, j + g.lag x ∈ m.recuts
  classical
  let S := m.recuts.filter ok
  refine ⟨S, filter_subset .., ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, b, _⟩ := mem_filter.mp hj
    exact ⟨(m.recut_bounds a).1, b⟩
  · intro j hj
    exact (mem_filter.mp hj).2.2
  have cover : 1 ≤ (∑ j ∈ S, m.prob j) + m.recutTail g.N + ∑ x : (T).Pool, m.lost (g.lag x) := by
    simp only [S, Micro.recutTail, Micro.lost, sum_filter]
    rw [← m.sum_prob, sum_comm (s := univ), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    split
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    rename_i hn
    split
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left le_rfl) (by positivity)
    rename_i lt
    obtain ⟨x, hx⟩ : ∃ x : (T).Pool, j + g.lag x ∉ m.recuts :=
      not_forall.mp (fun a => hn ⟨(not_le.mp lt).le, a⟩)
    have hx0 : 0 ≤ j + g.lag x :=
      add_nonneg (m.recut_bounds hj).1 (mul_nonneg (by positivity) g.log_pos.le)
    rw [add_zero, zero_add]
    apply le_trans _ (single_le_sum (by intros; positivity) (mem_univ x))
    rw [ite_eq_left ⟨hx0, hx⟩]
  have tail : m.recutTail g.N ≤ 1/(4*g.B) := by
    refine (m.tail_nat _).trans ?_
    rw [neg_div, exp_neg]
    growth [g.tail, g.littleB]
  have eq : 1/(2*g.B) = 1/(4*g.B)+1/(4*g.B) := by ring
  linarith only [cover, tail, h, eq]

open Filter Topology in
private lemma picks :
    ∀ᶠ m in comap Micro.M atTop, ∃ S, Picks g pair run m S := by
  apply Growth.eventually
  intro U hu
  have H : BigMicro U id := tendsto_comap.mono_left hu
  have h : Tendsto (fun m : Micro => ∑ x : (T).Pool, m.lost (g.lag x)) U.f (𝓝 0) := by
    rw [← sum_const_zero (s := (univ : Finset (T).Pool))]
    refine tendsto_finsetSum _ fun x _ => H.lost ?_
    have hl : log g.q ∈ recutShift := by
      simpa only [Bounds.q, zoom, Nat.cast_pow] using log_nat_mem_recutShift (g.p.val ^ g.D)
    simpa [Bounds.lag] using recutShift.toAddSubmonoid.nsmul_mem hl ((T).level x)
  exact (h.eventually (ge_mem_nhds (show 0 < 1/(4*g.B) by positivity))).mono
    (fun m hm => picking g pair run m hm)

variable {g pair run m}

private lemma Picks.tip {S : Finset ℝ} (hs : Picks g pair run m S) :
    1/4 ≤ ∑ j ∈ S, if j ≤ 1 then m.prob j else 0 := by
  have h : ∑ j ∈ S, m.prob j ≤ (∑ j ∈ S, if j ≤ 1 then m.prob j else 0) + m.recutTail 1 := by
    rw [Micro.recutTail, sum_filter]
    apply le_trans _ (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg hs.sub (by intros; positivity)))
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split_ifs <;> linarith [m.prob_pos j]
  have ht : m.recutTail 1 ≤ 2/3 := by
    have := m.tail_nat 1
    rw [Nat.cast_one, neg_div, exp_neg] at this
    refine this.trans ((inv_le_iff_one_le_mul₀ (by positivity)).mpr ?_)
    linarith [add_one_le_exp (1/2)]
  have : 1/(2*g.B) ≤ 1/12 := by growth [g.littleB]
  linarith only [this, h, ht, hs.total]

variable (g pair run m)

private lemma loads_all (q : ℝ) :
    (T).loads q (T).N = ∑ x : (T).Pool, q⁻¹ ^ (T).level x := by
  rw [loads, filter_true_of_mem]
  exact fun x _ => level_le x

private def later (w : ℝ → ℝ) (v : ℝ) :=
  ∑ x : (T).Edge, w (v - g.lag (pair := pair) (run := run) (some x))

private lemma yield_sub (v : ℝ) (x : (T).Pool) :
    Yields m (v - g.lag x) = Yields m v * (√g.q)⁻¹ ^ (T).level x := by
  have d := (show 0 < g.q from zoom_pos ..)
  have h : exp (-(g.lag x)/2) = (√g.q)⁻¹ ^ (T).level x := by
    rw [Bounds.lag, show -(_ * _) / 2 = (T).level x * (-log (√g.q)) by
        rw [log_sqrt d.le]; ring, exp_nat_mul, exp_neg, exp_log (by positivity)]
  rw [←h, Yields, Yields, sub_eq_add_neg, m.prob_add, exp_add]
  rw [show -(g.lag x)/2 = - -(g.lag x)/2 + -(g.lag x) by ring, exp_add]
  ring

private lemma later_bounds (w : ℝ → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 (Yields m v)) (v : ℝ) :
    later g pair run w v ∈ Set.Icc 0 (Yields m v * (1/4)) := by
  constructor
  · exact sum_nonneg fun _ _ => (hw _).1
  have l := (sub_nonneg.mp (g.loads_gap_aux pair run g.wide).1).trans
    (g.load_interval_aux pair run g.wide).2
  rw [loads_all, Fintype.sum_option, show (T).level none = 0 from rfl, pow_zero] at l
  unfold later
  refine le_trans (sum_le_sum fun _ _ => (hw _).2) ?_
  simp_rw [yield_sub, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [l]) (by positivity)

private lemma greedy (S : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ v, w v ∈ Set.Icc 0 (Yields m v)) ∧ (∀ v ∉ S, w v = 0) ∧
      ∀ v ∈ S, w v = Yields m v - later g pair run w v := by
  induction S using induction_on_max with
  | empty => exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨w, hw, z, h⟩ := ih
    let t v := if v=a then Yields m a - later g pair run w a else w v
    refine ⟨t, ?_, ?_, ?_⟩
    · intro v
      unfold t
      split
      · subst v
        obtain ⟨l, u⟩ := later_bounds g pair run m w hw a
        constructor <;> linarith
      · exact hw v
    · intro v hv
      rw [mem_insert, not_or] at hv
      unfold t
      rw [ite_eq_right hv.1, z _ hv.2]
    intro v hv
    have hle : v ≤ a := (mem_insert.mp hv).elim le_of_eq (fun h' => (ha _ h').le)
    rw [show later g pair run t v = later g pair run w v from sum_congr rfl (fun x _ =>
      ite_eq_right ((sub_lt_self _ (mul_pos (by rw [level]; positivity) g.log_pos)).trans_le hle).ne)]
    rcases mem_insert.mp hv with rfl|hv
    · simp [t]
    · simpa [t, (ha v hv).ne] using h v hv

private def take (S : Finset ℝ) (w : ℝ → ℝ) (v : ℝ) :=
  ∑ j ∈ S, ∑ x : (T).Pool, if j + g.lag x = v then w j else 0

variable {g pair run m} {S : Finset ℝ} {w : ℝ → ℝ}

private lemma cost_eq (z : ∀ v ∉ S, w v = 0) (v : ℝ) :
    take g pair run S w v = w v + later g pair run w v := by
  have h (x : (T).Pool) :
      ∑ j ∈ S, (if j + g.lag x = v then w j else 0) = w (v - g.lag x) := by
    simp only [← eq_sub_iff_add_eq, sum_ite_eq']
    split
    · rfl
    · exact (z _ ‹_›).symm
  rw [take, sum_comm]
  simp_rw [h]
  rw [Fintype.sum_option, show g.lag (none : (T).Pool) = 0 by simp [Bounds.lag], sub_zero]
  rfl

private lemma balance (hs : Picks g pair run m S) :
    ∑ v ∈ m.recuts, take g pair run S w v * exp (-v) =
      (∑ j ∈ S, w j * exp (-j)) * (T).loads g.q (T).N := by
  simp only [take, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm, loads_all, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left (hs.shifts j hj x)]
  rw [neg_add, exp_add, Bounds.lag, exp_neg (_*_),
    exp_nat_mul, exp_log (zoom_pos ..), ←inv_pow, mul_assoc]

private lemma ye (m : Micro) (j : ℝ) : Yields m j * exp (-j) = m.prob j := by
  rw [Yields, mul_assoc, ← exp_add]; simp

private lemma den (hs : Picks g pair run m S) (hw : ∀ v, w v ∈ Set.Icc 0 (Yields m v))
    (z : ∀ v ∉ S, w v = 0)
    (h : ∀ v ∈ S, w v = Yields m v - later g pair run w v) :
    let d := ∑ j ∈ S, w j * exp (-j)
    d ∈ Set.Ioc 0 1 ∧ d⁻¹ ≤ (1+g.B⁻¹) * load g.b g.q pair run := by
  intro d
  have hd : 0 ≤ d := sum_nonneg fun j _ => mul_nonneg (hw j).1 (by positivity)
  have H : 1 - 1/(2*g.B) ≤ d * load g.b g.q pair run := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_nonneg.mp (g.loads_gap pair run).1) hd)
    dsimp [d]
    rw [← balance hs]
    have c v : 0 ≤ take g pair run S w v :=
      sum_nonneg fun j _ => sum_nonneg fun _ _ => by split <;> [exact (hw j).1;exact le_rfl]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs.sub
      (fun v _ _ => mul_nonneg (c v) (by positivity)))
    refine hs.total.trans (sum_le_sum fun j hj => ?_)
    rw [cost_eq z, h j hj, sub_add_cancel, ye]
  have a : 1 ≤ d * ((1+g.B⁻¹)*load g.b g.q pair run) := by
    rw [mul_left_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left H (by positivity))
    have := g.B_pos
    field_simp
    linarith [g.littleB]
  have dp : 0 < d := hd.lt_of_ne (fun hz => by rw [← hz] at a; norm_num at a)
  refine ⟨⟨dp, ?_⟩, (inv_le_iff_one_le_mul₀ dp).mpr ?_⟩
  · rw [← m.sum_prob]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs.sub (by intros; positivity))
    refine sum_le_sum fun j _ => ?_
    rw [← ye]
    exact mul_le_mul_of_nonneg_right (hw j).2 (by positivity)
  · first | exact a | rwa [mul_comm]

private lemma normalize (hs : Picks g pair run m S) :
    Nonempty (Launch g pair run m) := by
  obtain ⟨w, hw, z, h⟩ := greedy g pair run m S
  let d := ∑ j ∈ S, w j * exp (-j)
  have H : d ∈ Set.Ioc 0 1 ∧ d⁻¹ ≤ (1+g.B⁻¹) * load g.b g.q pair run := den hs hw z h
  have dp := H.1.1
  refine ⟨⟨S, fun j => d⁻¹ * w j.val, ?_,
    ?_, ?_, fun j => hs.range _ j.prop, fun j => hs.shifts _ j.prop, ?_⟩⟩
  · intro j
    refine mul_pos (by positivity) ?_
    linarith only [Yields_pos m j.val, h _ j.prop, (later_bounds g pair run m w hw j.val).2]
  · simp only [mul_assoc, ← mul_sum]
    rw [sum_coe_sort S (fun j => w j * exp (-j))]
    exact inv_mul_cancel₀ dp.ne'
  · rw [sum_coe_sort S (fun j => if j ≤ 1 then d⁻¹ * w j else 0)]
    refine le_trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hs.tip
      (show 0 ≤ (1/2:ℝ) by norm_num))) ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    split
    · apply le_trans _ (le_mul_of_one_le_left (hw j).1 ((one_le_inv₀ dp).mpr H.1.2))
      have : m.prob j ≤ Yields m j := le_mul_of_one_le_right (by positivity)
        (one_le_exp (hs.range j hj).1)
      linarith only [this, h j hj, (later_bounds g pair run m w hw j).2, (m.prob_pos j)]
    · rw [mul_zero]
  · intro v
    simp_rw [← mul_ite_zero, ← mul_sum]
    rw [sum_coe_sort S (fun j => ∑ x : (T).Pool, if j + g.lag x = v then w j else 0)]
    apply le_trans _ (mul_le_mul_of_nonneg_right H.2 (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change take g pair run S w v ≤ _
    rw [cost_eq z]
    by_cases hv : v ∈ S
    · rw [h v hv, sub_add_cancel]
    · rw [z _ hv, zero_add]
      linarith only [(later_bounds g pair run m w hw v).2, Yields_pos m v]

open Filter in
lemma eventual (g : Bounds) :
    ∀ᶠ m in comap Micro.M atTop, ∀ pair run, Nonempty (Launch g pair run m) := by
  simp only [eventually_all]
  intro pair run
  exact (picks g pair run).mono (by rintro _ ⟨_, h⟩; exact normalize h)

end Launch
end OAI.NumberTheory.Langlands.LatticeModifications.Engine

