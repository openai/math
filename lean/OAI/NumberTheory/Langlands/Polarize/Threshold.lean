module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Polarization by binary updates

Paper 2, near Eq. polarization. For the pair of Arıkan updates
`x ↦ x²`, `x ↦ 1 - (1 - x)²` of the unit interval, separate any two values
by iterating updates. Also obtain a (deterministic) sequence polarizing
about one good threshold, controlling a cost supermartingale on update words.
The latter replaces the manuscript's probabilistic argument using simultaneous
thresholds and Fatou.

Proof of `threshold`: normalize cost to seek words of cost < 1. Call an interval viable
if some word's cost is less than the gap between the updated endpoints. We can choose
such a word also polarizing any two test points to error much smaller than the margin
(gap minus cost): near-maximize the margin minus a small multiple of the sum of their
updated energies `x(1-x)`. In one update, mean margin cannot decrease and mean energy
drops by its square, so any near-maximizer has tiny energies.

It follows any viable interval (a) has words of cost < 1 polarizing its endpoints;
(b) has a viable strict subinterval avoiding any specified point — split there,
polarize it, and the margin stays positive on one side. Nested intervals avoiding
the rationals and the specified bad set finish.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Polarize

open Set Filter Topology

local notation "I" => Icc (0 : ℝ) 1

/-- Update word in reverse chronological order (`true`: square). -/
def updates : List Bool → ℝ → ℝ
  | [], x => x
  | true :: s, x => updates s x ^ 2
  | false :: s, x => 1 - (1 - updates s x) ^ 2

theorem updates_mem (s : List Bool) {x : ℝ} (hx : x ∈ I) : updates s x ∈ I := by
  induction s with
  | nil => simpa only [updates]
  | cons b s ih =>
    obtain ⟨h0, h1⟩ := ih
    cases b <;> rw [updates] <;> constructor <;>
      nlinarith [sq_nonneg (1 - updates s x)]

theorem updates_mono (s : List Bool) : MonotoneOn (updates s) I := by
  induction s with
  | nil => intro x hx y hy h; simpa only [updates]
  | cons b s ih =>
    intro x hx y hy h
    cases b <;> rw [updates, updates]
    · exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 (updates_mem s hy).2)
        (sub_le_sub_left (ih hx hy h) _) 2) _
    · exact pow_le_pow_left₀ (updates_mem s hx).1 (ih hx hy h) 2

theorem updates_continuous (s : List Bool) : Continuous (updates s) := by
  induction s with
  | nil =>
    change Continuous (fun x => updates [] x)
    simp only [updates]; exact continuous_id
  | cons b s ih =>
    change Continuous (fun x => updates _ x)
    cases b <;> simp only [updates]
    · exact continuous_const.sub ((continuous_const.sub ih).pow 2)
    · exact ih.pow 2

private def energy (x : ℝ) := x * (1 - x)

private theorem energy_mem {x : ℝ} (hx : x ∈ I) : energy x ∈ I :=
  ⟨mul_nonneg hx.1 (sub_nonneg.2 hx.2),
    (mul_le_of_le_one_left (sub_nonneg.2 hx.2) hx.2).trans (sub_le_self _ hx.1)⟩

private theorem edge {x t : ℝ} (ht : 0 < t) (h : energy x ^ 2 < (t * t) ^ 2) :
    x < t ∨ 1 - x < t := by
  by_contra! hh
  refine (not_le.2 h) (pow_le_pow_left₀ (mul_nonneg ht.le ht.le) ?_ 2)
  exact mul_le_mul hh.1 hh.2 ht.le (ht.le.trans hh.1)

private theorem energy_step (s : List Bool) (x : ℝ) :
    energy (updates (true :: s) x) + energy (updates (false :: s) x) =
      2 * (energy (updates s x) - energy (updates s x) ^ 2) := by
  rw [updates, updates]
  unfold energy
  ring

private theorem mean_step (s : List Bool) (x : ℝ) :
    updates (true :: s) x + updates (false :: s) x = 2 * updates s x := by
  rw [updates, updates]
  ring

variable {cost : List Bool → ℝ} (hn : ∀ s, 0 ≤ cost s)
    (hcost : ∀ s, cost (true :: s) + cost (false :: s) ≤ 2 * cost s)

private def viable (cost : List Bool → ℝ) (a b : ℝ) : Prop :=
  ∃ s, cost s < updates s b - updates s a

-- A bounded-above potential can't have uniformly positive mean growth at
-- every sufficiently high state.
private theorem max_principle {p gain : List Bool → ℝ} (hp : BddAbove (range p))
    (hg : ∀ s, 2 * (p s + gain s) ≤ p (true :: s) + p (false :: s))
    {a : ℝ} (ha : ∃ s, a < p s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, a < p s ∧ gain s < δ := by
  obtain ⟨s₀, hs₀⟩ := ha
  have hm : max a (iSup p - δ) < iSup p :=
    max_lt (hs₀.trans_le (le_ciSup hp _)) (sub_lt_self _ hδ)
  obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup hm
  obtain ⟨hs, he⟩ := max_lt_iff.mp hs
  exact ⟨s, hs, by linarith only [he, hg s, le_ciSup hp (true :: s), le_ciSup hp (false :: s)]⟩

include hn hcost in
private theorem improve {a b x y ε : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hv : viable cost a b)
    (hx : x ∈ I) (hy : y ∈ I) (hε : 0 < ε) :
    ∃ s t, 0 < t ∧ t ≤ ε ∧ cost s + t < updates s b - updates s a ∧
      (updates s x < t ∨ 1 - updates s x < t) ∧ (updates s y < t ∨ 1 - updates s y < t) := by
  let gap s := updates s b - updates s a - cost s
  obtain ⟨s₀, hs₀⟩ := hv
  obtain ⟨t, ht, hts⟩ := exists_between (show 0 < min ε (gap s₀ / 3) from
    lt_min hε (div_pos (sub_pos.2 hs₀) (by norm_num)))
  obtain ⟨hte, htg⟩ := lt_min_iff.mp hts
  let p s := gap s - t * (energy (updates s x) + energy (updates s y))
  let gain s := t * (energy (updates s x) ^ 2 + energy (updates s y) ^ 2)
  have p_le s : p s ≤ gap s := sub_le_self _ (mul_nonneg ht.le (add_nonneg
    (energy_mem (updates_mem s hx)).1 (energy_mem (updates_mem s hy)).1))
  have hp : BddAbove (range p) := by
    use 1
    rintro _ ⟨s, rfl⟩
    exact (p_le s).trans ((sub_le_self _ (hn s)).trans
      ((sub_le_self _ (updates_mem s ha).1).trans (updates_mem s hb).2))
  have hp₀ : t < p s₀ := by
    dsimp only [p]
    linarith only [htg, mul_le_mul_of_nonneg_left (add_le_add
      (energy_mem (updates_mem s₀ hx)).2 (energy_mem (updates_mem s₀ hy)).2) ht.le]
  have hg s : 2 * (p s + gain s) ≤ p (true :: s) + p (false :: s) := by
    dsimp only [p, gain, gap]
    linarith only [mean_step s a, mean_step s b, hcost s,
      congrArg (t * ·) (energy_step s x), congrArg (t * ·) (energy_step s y)]
  obtain ⟨s, hs, he⟩ := max_principle hp hg ⟨_, hp₀⟩
    (show 0 < t * (t * t) ^ 2 by positivity)
  have he' := (mul_lt_mul_iff_right₀ ht).mp he
  exact ⟨s, t, ht, hte.le, lt_sub_iff_add_lt'.mp (hs.trans_le (p_le s)),
    edge ht ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt he'),
    edge ht ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he')⟩

include hn hcost in
private theorem polar {a b ε : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hv : viable cost a b)
    (hε : 0 < ε) :
    ∃ s, cost s < 1 ∧ updates s a < ε ∧ 1 - ε < updates s b := by
  obtain ⟨s, t, ht, hte, h, hx, hy⟩ := improve hn hcost ha hb hv ha hb hε
  have h₁ := (updates_mem s ha).1
  have h₂ := (updates_mem s hb).2
  have h₃ := hn s
  exact ⟨s, by linarith, by cases hx <;> linarith, by cases hy <;> linarith⟩

/-- Polarize any two distinct values simultaneously. -/
theorem separate {a b ε : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hε : 0 < ε) :
    ∃ s, updates s a < ε ∧ 1 - ε < updates s b := by
  have h : viable (fun _ => 0) a b := ⟨[], by simpa [updates]⟩
  obtain ⟨s, -, hs⟩ := polar (fun _ => le_rfl) (fun _ => by norm_num)
    ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ h hε
  exact ⟨s, hs⟩

private structure Interval (cost : List Bool → ℝ) where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a < b
  hb : b ≤ 1
  hv : viable cost a b

private theorem Interval.left (J : Interval cost) : J.a ∈ I :=
  ⟨J.ha, J.hab.le.trans J.hb⟩

private theorem Interval.right (J : Interval cost) : J.b ∈ I :=
  ⟨J.ha.trans J.hab.le, J.hb⟩

private theorem shrink (J : Interval cost) :
    ∃ K : Interval cost, J.a < K.a ∧ K.b < J.b := by
  obtain ⟨s, hs⟩ := J.hv
  have ca : ContinuousAt (fun t => J.a + t) 0 := continuousAt_const.add continuousAt_id
  have cb : ContinuousAt (fun t => J.b - t) 0 := continuousAt_const.sub continuousAt_id
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), J.a + t < J.b - t ∧
      cost s < updates s (J.b - t) - updates s (J.a + t) :=
    (ca.eventually_lt cb (by simpa using J.hab)).and
      (continuousAt_const.eventually_lt (((updates_continuous s).continuousAt.comp cb).sub
        ((updates_continuous s).continuousAt.comp ca)) (by simpa))
  obtain ⟨t, ht, hab, hv⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      (hev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨⟨_, _, add_nonneg J.ha ht.le, hab, (sub_le_self _ ht.le).trans J.hb, s, hv⟩,
    lt_add_of_pos_right _ ht, sub_lt_self _ ht⟩

include hn hcost in
private theorem avoid (J : Interval cost) (r : ℝ) :
    ∃ K : Interval cost, J.a < K.a ∧ K.b < J.b ∧ (r < K.a ∨ K.b < r) := by
  rcases le_or_gt r J.a with hr | hr
  · obtain ⟨K, h, h'⟩ := shrink J
    exact ⟨K, h, h', .inl (hr.trans_lt h)⟩
  rcases le_or_gt J.b r with hr' | hr'
  · obtain ⟨K, h, h'⟩ := shrink J
    exact ⟨K, h, h', .inr (h'.trans_le hr')⟩
  have hm : r ∈ I := ⟨J.ha.trans hr.le, hr'.le.trans J.hb⟩
  obtain ⟨s, t, -, -, hv, hx, -⟩ := improve hn hcost J.left J.right J.hv hm hm zero_lt_one
  rcases hx with hx | hx
  · have hvi : viable cost r J.b :=
      ⟨s, by linarith only [hx, hv, (updates_mem s J.left).1]⟩
    obtain ⟨K, h, h'⟩ := shrink ⟨r, J.b, hm.1, hr', J.hb, hvi⟩
    exact ⟨K, hr.trans h, h', .inl h⟩
  · have hvi : viable cost J.a r :=
      ⟨s, by linarith only [hx, hv, (updates_mem s J.right).2]⟩
    obtain ⟨K, h, h'⟩ := shrink ⟨J.a, r, J.ha, hr, hm.2, hvi⟩
    exact ⟨K, h, h'.trans hr', .inr h'⟩

include hn hcost in
private theorem sequence (J : Interval cost) {bad : Set ℝ} (hc : bad.Countable) :
    ∃ q ∈ Ioo J.a J.b, q ∉ bad ∧ ∃ s : ℕ → List Bool, (∀ n, cost (s n) < 1) ∧
      (∀ x ∈ I, x < q → Tendsto (fun n => updates (s n) x) atTop (𝓝 0)) ∧
      (∀ x ∈ I, q < x → Tendsto (fun n => updates (s n) x) atTop (𝓝 1)) := by
  obtain ⟨r, hr⟩ := (hc.union (countable_range ((↑) : ℚ → ℝ))).exists_eq_range
    (Nonempty.inr (range_nonempty _))
  choose child ha hb hav using avoid hn hcost
  let K : ℕ → Interval cost := Nat.rec J (fun n X => child X (r n))
  have ma : StrictMono (fun n => (K n).a) := strictMono_nat_of_lt_succ fun n => ha _ _
  have mb : StrictAnti (fun n => (K n).b) := strictAnti_nat_of_succ_lt fun n => hb _ _
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Icc (K n).a (K n).b)
    (fun n => Icc_subset_Icc (ha _ _).le (hb _ _).le)
    (fun n => nonempty_Icc.2 (K n).hab.le) isCompact_Icc (fun _ => isClosed_Icc)
  replace hq := mem_iInter.mp hq
  refine ⟨q, ⟨(ma (Nat.lt_succ_self 0)).trans_le (hq 1).1,
    (hq 1).2.trans_lt (mb (Nat.lt_succ_self 0))⟩, ?_, ?_⟩
  · intro hbad
    obtain ⟨n, rfl⟩ := (show q ∈ range r by rw [← hr]; exact .inl hbad)
    exact (hav (K n) (r n)).elim (not_lt.2 (hq (n + 1)).1) (not_lt.2 (hq (n + 1)).2)
  obtain ⟨e, -, he, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose s hc' hl hu using fun n => polar hn hcost (K n).left (K n).right (K n).hv (he n)
  refine ⟨s, hc', ?_, ?_⟩
  · intro x hx hxq
    obtain ⟨y, hxy, hyq⟩ := exists_rat_btwn hxq
    obtain ⟨n, hn⟩ := (show (y : ℝ) ∈ range r by rw [← hr]; exact .inr ⟨_, rfl⟩)
    rw [← hn] at hxy hyq
    have hy := (hav (K n) (r n)).resolve_right (hyq.trans_le (hq (n + 1)).2).not_gt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun i => (updates_mem (s i) hx).1)
    filter_upwards [eventually_ge_atTop (n + 1)] with i hi
    exact (updates_mono _ hx (K i).left
      ((hxy.trans hy).le.trans (ma.monotone hi))).trans (hl i).le
  · intro x hx hqx
    obtain ⟨y, hqy, hyx⟩ := exists_rat_btwn hqx
    obtain ⟨n, hn⟩ := (show (y : ℝ) ∈ range r by rw [← hr]; exact .inr ⟨_, rfl⟩)
    rw [← hn] at hqy hyx
    have hy := (hav (K n) (r n)).resolve_left ((hq (n + 1)).1.trans_lt hqy).not_gt
    have hl' : Tendsto (fun i => 1 - e i) atTop (𝓝 1) := by simpa using hlim.const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' tendsto_const_nhds ?_
      (Eventually.of_forall fun i => (updates_mem (s i) hx).2)
    filter_upwards [eventually_ge_atTop (n + 1)] with i hi
    exact (hu i).le.trans (updates_mono _ (K i).right hx
      ((mb.antitone hi).trans (hy.trans hyx).le))

include hn hcost in
/-- If `cost` is nonnegative and supermartingale for fair updates, and
`cost [] < (b - a) * B`, there is a sequence of words of cost `< B` polarizing
around a threshold `q ∈ (a,b)`, which may be required to avoid any given
countable set. (The words need not be compatible.) -/
theorem threshold {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : cost [] < (b - a) * B) {bad : Set ℝ} (hc : bad.Countable) :
    ∃ q ∈ Ioo a b, q ∉ bad ∧ ∃ s : ℕ → List Bool, (∀ n, cost (s n) < B) ∧
      (∀ x ∈ I, x < q → Tendsto (fun n => updates (s n) x) atTop (𝓝 0)) ∧
      (∀ x ∈ I, q < x → Tendsto (fun n => updates (s n) x) atTop (𝓝 1)) := by
  have hB : 0 < B := pos_of_mul_pos_right ((hn []).trans_lt h) (sub_nonneg.2 hab.le)
  let c s := cost s / B
  have hn' s : 0 ≤ c s := div_nonneg (hn s) hB.le
  have hcost' s : c (true :: s) + c (false :: s) ≤ 2 * c s := by
    unfold c
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcost s) hB.le
  have hv : viable c a b := ⟨[], by simpa [c, updates, div_lt_iff₀ hB]⟩
  obtain ⟨q, hq, hgood, s, hs, hp⟩ := sequence hn' hcost' ⟨a, b, ha, hab, hb, hv⟩ hc
  exact ⟨q, hq, hgood, s, fun n => (div_lt_one hB).mp (hs n), hp⟩

end OAI.NumberTheory.Langlands.Polarize
