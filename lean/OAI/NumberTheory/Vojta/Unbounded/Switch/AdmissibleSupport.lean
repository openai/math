module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalComparison
public import OAI.NumberTheory.Vojta.Unbounded.Switch.SmallPrimes
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# An admissible set containing the relevant support

At sufficiently late stages, active places include any place where
some test is non-unit. We also make a place active when its step fits
in designated slack; since this slack grows pointwise, we exhaust any
fixed primes.

The total step over active places is of order at most our height
scale: step supported on non-units is controlled by heights as
usual, and the slack has total bounded by a given fraction of the
scale.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

variable {s : Stage} {I A : Type}

namespace Menu
variable (m : Menu s I A)

private lemma finite_active (c : s.ι → Error) (i : s.ι) : {v | m.Active c i v}.Finite := by
  have hp : ∀ᶠ v : Place (s.F i) in cofinite, 0 < ArithmeticJacobian.step v :=
    Place.eventually_iff_fin.mpr (Eventually.of_forall ArithmeticJacobian.step_fin_pos)
  have hc : ∀ᶠ v : Place (s.F i) in cofinite, c i v.base = 0 :=
    eventually_cofinite.mpr (Place.hasFiniteSupport_base (c i).hasFiniteSupport)
  have ht : ∀ᶠ v : Place (s.F i) in cofinite, ∀ t ∈ m.tests, loc t i v = 0 :=
    m.tests.eventually_all.mpr fun _ _ => Place.eventually_log _
  suffices ∀ᶠ v in cofinite, ¬ m.Active c i v by simpa using eventually_cofinite.mp this
  filter_upwards [hp, hc, ht] with v hp' hc' ht'
  rintro (h|⟨t, h, he⟩)
  · exact hp'.not_ge (h.trans hc'.le)
  · rw [ht' t h, abs_zero] at he
    exact hp'.not_ge he

private lemma exhaust {c : s.ι → Error} (hc : Tendsto c s.u atTop) (p) :
    ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.base = p → m.Active c i v := by
  let b (q : Option Nat.Primes) := q.elim 0 (fun p' => Real.log (p'.val : ℝ))
  filter_upwards [tendsto_atTop.mp hc (Finsupp.single p (b p))] with i hi v hv
  subst p
  refine Or.inl (le_trans ?_ (hi _))
  rw [Finsupp.single_eq_same]
  cases v with
  | inf _ => exact le_rfl
  | fin v =>
    exact (le_add_of_nonneg_left (ArithmeticJacobian.ram_nonneg _)).trans_eq
      (ArithmeticJacobian.ram_add_step v)

private lemma unit_outside (c : s.ι → Error) :
    ∀ᶠ i in s.u, ∀ v : Place (s.F i), ¬ m.Active c i v →
      ∀ t ∈ m.tests, v.abv (s.ev t i) = 1 := by
  filter_upwards [m.tests.eventually_all.mpr (fun _ ht => s.ev_ne_zero (m.nonzero ht))]
    with i hi v hv t ht
  by_contra h
  refine hv (Or.inr ⟨t, ht, ?_⟩)
  cases v with
  | inf _ => exact abs_nonneg _
  | fin v =>
    exact (ArithmeticLimit.ticks_fin v _).le_abs_log (v.abv.pos (hi t ht)) h

private lemma abs_loc_bound (i) (t : s.K) (S : Finset (Place (s.F i))) :
    ∑ v ∈ S, v.weight * |loc t i v| ≤ 2 * height (s.ev t i) := by
  refine sum_le_hasMean ⟨?_, ArithmeticLimit.abs_log_sum _⟩ (fun v => abs_nonneg _) S
  rw [Gauge.light_place]
  simpa [Function.HasFiniteSupport, Function.support, loc] using
    Place.hasFiniteSupport_log (s.ev t i)

private lemma step_active (c : s.ι → Error) (i) (hc : 0 ≤ c i)
    (v) (hv : m.Active c i v) :
    ArithmeticJacobian.step v ≤ c i v.base + ∑ t ∈ m.tests, |loc t i v| := by
  rcases hv with h|⟨t, ht, h⟩
  · exact le_add_of_le_of_nonneg h (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  · exact le_add_of_nonneg_of_le (hc _) (h.trans (Finset.single_le_sum
      (f := fun t => |loc t i v|) (fun _ _ => abs_nonneg _) ht))

public lemma exists_admissible_support {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : s.ι → Error) (S : ∀ i, Finset (Place (s.F i))),
      Tendsto c s.u atTop ∧ s.Admissible m.x S ∧
      (∀ i, ∀ v ∈ S i, m.Active c i v) ∧
      (∀ᶠ i in s.u, ∀ v ∉ S i, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1) ∧
      ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * c i v.base) ≤ δ * s.H i := by
  obtain ⟨c, hc, hn, htotal⟩ := exists_slack s hδ
  let S i := (m.finite_active c i).toFinset
  have mem i v : v ∈ S i ↔ m.Active c i v := Set.Finite.mem_toFinset _
  have outside : ∀ᶠ i in s.u, ∀ v ∉ S i, ∀ t ∈ m.tests, v.abv (s.ev t i) = 1 := by
    simpa only [mem] using m.unit_outside c
  have slack : ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * c i v.base) ≤ δ * s.H i := by
    filter_upwards [htotal] with i hi
    exact (sum_le_hasMean (hasMean_base _ _) (fun v => hn i _) _).trans hi
  refine ⟨c, S, hc, ⟨?_, ?_, ?_⟩, fun i v => (mem i v).mp, outside, slack⟩
  · intro p
    simpa only [mem] using m.exhaust hc p
  · exact outside.mono fun _ h v hv k => (h v hv _ (m.mem_x k)).le
  choose C hC using s.ev_height
  refine ⟨δ + ∑ t ∈ m.tests, 2 * C t, ?_⟩
  filter_upwards [slack, m.tests.eventually_all.mpr (fun t _ => hC t)] with i hi hi'
  refine le_trans (Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
    (m.step_active c i (hn i) v ((mem i v).mp hv)) v.weight_pos.le)) ?_
  rw [add_mul, Finset.sum_mul]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  apply add_le_add hi
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mul_assoc]
  exact (abs_loc_bound ..).trans (by gcongr; exact hi' _ ht)

end Menu
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
