module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move

/-!
At a hole, coalesce.

We merge the mobile player into a stationed peer, combining masses (not changing
any position or contact of survivors). The merger rate is designed so that
rates compute on this new board; the mobile player can be deleted free if
past the agreement threshold (by a ticket from cable construction).

All loads stay the same. The chip size is a first-variation scale: penalty
increase is at most six chips since the mobile player is heavier (weakly).
A ticket shortfall is controlled by paying at most one chip for deletion
(both players together must then be very heavy, so the mobile player is too).
Cash covers both.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

namespace Move

variable {R : Campaign p K I} (M : Move R) {k d : I} {y : K}

def merge (k : I) : Board K I :=
  { M.b with
    s := M.b.s.erase M.i
    m := fun d => if d = k then M.b.m M.i + M.b.m k else M.b.m d }

lemma old (hd : d ∈ (M.merge k).s) : d ∈ M.b.s := mem_of_mem_erase hd

lemma kept (hk : k ∈ M.peers) : k ∈ (M.merge k).s :=
  mem_erase.mpr ⟨(peer hk).2.1, (peer hk).1⟩

lemma mass_here : (M.merge k).m k = M.b.m M.i + M.b.m k := ite_eq_left rfl

lemma mass_there (hd : d ≠ k) : (M.merge k).m d = M.b.m d := ite_eq_right hd

variable (hk : k ∈ M.peers)
include hk

lemma merge_sum_diff (f g : I → ℝ)
    (h : ∀ d ∈ (M.merge k).s, d ≠ k → g d = f d) :
    (∑ d ∈ (M.merge k).s, g d) - (∑ d ∈ M.b.s, f d) =
      g k - f k - f M.i := by
  have aux : (∑ d ∈ (M.merge k).s, (g d - f d)) = g k - f k :=
    sum_eq_single_of_mem k (M.kept hk) fun d hd hne => sub_eq_zero.mpr (h d hd hne)
  rw [← sum_erase_add _ f M.a.live, ← sub_sub,
    ← show (M.merge k).s = M.b.s.erase M.i from rfl, ← sum_sub_distrib, aux]

lemma merge_sum (f : I → ℝ) (h : f k = f M.i) :
    (∑ d ∈ (M.merge k).s, f d * (M.merge k).m d) =
      ∑ d ∈ M.b.s, f d * M.b.m d := by
  rw [← sub_eq_zero, M.merge_sum_diff hk, M.mass_here, h]
  · ring
  exact fun d _ hd => by rw [M.mass_there hd]

lemma merge_load (hd : d ∈ (M.merge k).s) : (M.merge k).load d = M.b.load d :=
  M.merge_sum hk (M.b.d d) (M.a.col hk (M.old hd))

lemma merge_ready : Ready R (M.merge k) M.j M.l M.t where
  top := M.a.top
  bottom := M.a.bottom
  ordered := M.a.ordered
  stage := M.a.stage
  unit {d} hd := by
    by_cases h : d = k
    · rw [h, M.mass_here]
      exact (M.a.unit M.a.live).trans (le_add_of_nonneg_right (M.a.pos (peer hk).1).le)
    rw [M.mass_there h]
    exact M.a.unit (M.old hd)
  rational {d} hd := by
    by_cases h : d = k
    · rw [h, M.mass_here]
      exact (M.a.rational M.a.live).add (M.a.rational (peer hk).1)
    rw [M.mass_there h]
    exact M.a.rational (M.old hd)
  mass := by simpa only [one_mul, M.a.mass] using M.merge_sum hk (fun _ => 1) rfl
  near hd := M.a.near (M.old hd)
  sep hd he := M.a.sep (M.old hd) (M.old he)
  nn hd he := M.a.nn (M.old hd) (M.old he)
  self hd := M.a.self (M.old hd)
  max hd he := M.a.max (M.old hd) (M.old he)
  cap {d} hd v hv h :=
    (M.merge_sum hk (fun e => min (M.b.d d e) v)
      (by rw [M.a.col hk (M.old hd)])).le.trans (M.a.cap (M.old hd) v hv h)

lemma merge_bound : R.Bound (M.merge k) M.j M.w := by
  apply M.next _ (M.merge_ready hk)
  refine M.a.reduce (fun h => notMem_erase _ _ (mem_filter.mp h).1) ?_
  intro d hd
  obtain ⟨h, e⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨M.old h, e⟩

lemma merge_D : R.rate (M.merge k) M.j k = M.D k := by
  rw [Campaign.rate, M.merge_load hk (M.kept hk), M.mass_here, M.a.load_peer hk,
    show (M.merge k).d k k = M.t from M.a.at_peer hk]
  rfl

lemma merge_rate (hd : d ∈ (M.merge k).s) : M.rate (M.spike k) d = R.rate (M.merge k) M.j d := by
  by_cases h : d = k
  · rw [h, M.merge_D hk, M.rate_spike_k hk]
  rw [rate, ite_eq_right (mem_erase.mp hd).1, spike, ite_eq_right h, zero_mul, zero_div, sub_zero,
    Campaign.rate, Campaign.rate, M.merge_load hk hd, M.mass_there h]
  rfl

lemma D_strict : M.D k ∈ Set.Ioo R.h R.h⁻¹ :=
  M.merge_D hk ▸ (M.merge_ready hk).strict (M.kept hk)

lemma merge_orders (y : K) :
    orders M.b.s (M.pos y) (M.rate (M.spike k)) =
      insert (y, M.D k)
        (orders (M.merge k).s (M.merge k).x (R.rate (M.merge k) M.j)) := by
  rw [← insert_erase M.a.live, orders_insert, M.rate_spike_i hk,
    show M.pos y M.i = y from ite_eq_left rfl]
  exact congrArg _ (orders_congr (fun d hd => ite_eq_right (mem_erase.mp hd).1)
    (fun _ => M.merge_rate hk))

lemma merge_penalty : R.penalty (M.merge k) - R.penalty M.b ≤ 6 * M.chip k := by
  rw [Campaign.penalty, Campaign.penalty, M.merge_sum_diff hk,
    M.merge_load hk (M.kept hk), M.a.load_peer hk, M.mass_here,
    chip, ← W]
  · have h := mul_nonneg (mul_nonneg (mul_nonneg M.Wnn (M.a.pos M.a.live).le)
      (M.a.pos (peer hk).1).le) (sub_nonneg.mpr (M.a.lighter hk))
    linarith only [h]
  exact fun d hd h => by rw [M.merge_load hk hd, M.mass_there h]

lemma gap' : R.g ≤ (2 * M.D k) * M.b.m M.i := by
  rw [mul_comm 2, mul_assoc]
  exact (M.D_gap hk).trans (mul_le_mul_of_nonneg_right (sub_le_self _ M.a.up)
    (mul_nonneg (by norm_num) (M.a.pos M.a.live).le))

lemma mismatch (hs : M.D k < R.P.start) :
    R.P.price M.j ^ 2 * terminalCoeff R.C / (2 * M.D k) + R.h ≤ M.chip k := by
  let U := 2 * R.C ^ 2 * terminalCoeff R.C
  have u : 0 ≤ U :=
    mul_nonneg (by positivity) (coeff_pos R.cpos).le
  have d := mul_pos (show (0:ℝ)<2 by norm_num) (R.hpos.trans (M.D_strict hk).1)
  have gap := M.gap' hk
  have m := (M.a.pos M.a.live).le
  have e := mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (R.price_pos M.a.top).le (R.sound.price_le _ M.a.top) 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (show (1:ℝ) ≤ 2 by norm_num)))
    (coeff_pos R.cpos).le
  calc
    _ ≤ (U / R.g + 1) * M.b.m M.i := by
      rw [add_mul, one_mul]
      refine add_le_add ((div_le_div_of_nonneg_right e d.le).trans ?_)
        (R.small.trans (M.a.unit M.a.live))
      rw [div_mul_eq_mul_div, div_le_div_iff₀ d R.gpos]
      rw [mul_assoc U (M.b.m _), mul_comm (M.b.m _)]
      exact mul_le_mul_of_nonneg_left gap u
    _ ≤ (U / R.g + 1) * M.b.m M.i * (2 * R.P.start * M.b.m M.i / R.g) := by
      apply le_mul_of_one_le_right
      · exact mul_nonneg (add_nonneg (div_nonneg u R.gpos.le) zero_le_one) m
      rw [one_le_div R.gpos]
      exact gap.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.le (by norm_num)) m)
    _ = R.weight 0 * M.b.m M.i ^ 2 := by
      rw [Campaign.weight, mul_zero, zero_div, Real.exp_zero, errorFactor]
      dsimp [U]
      ring
    _ ≤ M.chip k :=
      (mul_le_mul_of_nonneg_right (R.weight_mono (M.a.load_nonneg M.a.live))
        (sq_nonneg _)).trans (le_mul_of_one_le_right (mul_nonneg M.Wnn (sq_nonneg _))
          (M.a.unit (peer hk).1))

lemma merge_cost (t : M.Ticket k y) :
    M.cost (M.spike k) y - R.cost (M.merge k) M.j ≤ M.chip k := by
  rw [cost, Campaign.cost, M.merge_orders hk]
  have in_ : M.D k ∈ rates R.h := Set.Ioo_subset_Icc_self (M.D_strict hk)
  have allowed := (M.merge_ready hk).allows (Subset.refl _)
  rcases le_or_gt R.P.start (M.D k) with h | h
  · rw [t.2 h in_ _ allowed, sub_self]
    · exact M.chip_nn hk
    exact mem_image.mpr ⟨k, M.kept hk, Prod.ext rfl (M.merge_D hk)⟩
  exact (R.single M.a.top _ allowed y _ ⟨t.1, in_⟩).trans (M.mismatch hk h)

lemma hole (t : M.Ticket k y) : M.Good (M.spike k) y := by
  constructor
  · intro d hd
    by_cases h : d = M.i
    · rw [h, M.rate_spike_i hk]
      exact M.D_strict hk
    have h' := mem_erase.mpr ⟨h, hd⟩
    rw [M.merge_rate hk h']
    exact (M.merge_ready hk).strict h'
  have step := M.merge_bound hk
  rw [Campaign.Bound] at step
  linarith only [M.merge_cost hk t, step, M.merge_penalty hk, M.cash_spike hk]

end Move

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
