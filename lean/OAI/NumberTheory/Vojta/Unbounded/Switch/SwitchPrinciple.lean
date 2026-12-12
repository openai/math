module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalInterpolation
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Switch.StateInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.NewPlaceBound
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps

/-!
# Switch principle

This is the interpolation estimate of the manuscript's switch lemma. Given a
choice of Jacobian at each place, `exists_state_interpolation` supplies a common interpolation
parameter. The lemma `exists_admissible_extension` enlarges the set of places, preserves
admissibility for the target tuple and bounds the cost at each additional place.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter Real

/-- Accounting for a switch within a number field. -/
private lemma accounting {K : Type} [Field K] [NumberField K]
    {S S' : Finset (Place K)} {d : K} {E : Place K → ℝ} {j z : Place K → K}
    (hsub : S ⊆ S') (hd : ∀ v ∉ S', v.abv d = 1) (hj : ∀ v, j v ≠ 0)
    (hold : ∀ v ∈ S, v.abv (j v) ≤ v.abv (d * z v) * exp (E v))
    (hnew : ∀ v ∈ S', v ∉ S → 1 < v.abv (d * z v)) :
    ∑ v ∈ S, v.weight * (log (v.abv (j v)) - ArithmeticJacobian.step v) ≤
    (∑ v ∈ S', v.weight * (log (v.abv (z v)) - ArithmeticJacobian.step v)) +
    ∑ v ∈ S, v.weight * E v := by
  have hprod : ∑ v ∈ S', v.weight * log (v.abv d) = 0 := by
    have ho : ∀ v ∉ S', log (v.abv d) = 0 := fun v hv => by rw [hd v hv, log_one]
    exact (hasMean_of_support ho).eq.symm.trans (Gauge.hasMean_log d).eq
  have hmul (v : Place K) : v.abv (d * z v) ≤ exp (log (v.abv d) + log (v.abv (z v))) := by
    rw [map_mul, exp_add]
    exact mul_le_mul (le_exp_log _) (le_exp_log _) (v.abv.nonneg _) (exp_pos _).le
  let a (v : Place K) := log (v.abv d) + (log (v.abv (z v)) - ArithmeticJacobian.step v)
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ S, v.weight * a v := by
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ v.weight_pos.le
      have h := (hold v hv).trans (mul_le_mul_of_nonneg_right (hmul v) (exp_pos _).le)
      rw [← exp_add, ← log_le_iff_le_exp (v.abv.pos (hj v))] at h
      dsimp only [a]
      linarith only [h]
    _ ≤ ∑ v ∈ S', v.weight * a v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv hn =>
        mul_nonneg v.weight_pos.le ?_
      specialize hnew v hv hn
      have h := (log_add_step_le one_ne_zero ((map_one v.abv).trans_lt hnew)).trans
        ((log_le_iff_le_exp (one_pos.trans hnew)).mpr (hmul v))
      rw [map_one, log_one] at h
      dsimp only [a]
      linarith only [h]
    _ = _ := by simp only [a, mul_add, Finset.sum_add_distrib, hprod, zero_add]

private lemma bound_selection {s : Stage} {I : Type} [Finite I] {x : I → s.K}
    {S : ∀ i, Finset (Place (s.F i))} {J : Finset s.K} {σ : J → Bool}
    (hc : NegligibleFieldCost s.u s.H s.F) (hS : Admissible x S) (hne : ∀ j ∈ J, j ≠ 0)
    (hswitch : ∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t)
    {ε : ℝ} (hε : 0 < ε) (sel : ∀ i, Place (s.F i) → J) :
    ∀ᶠ i in s.u,
      ∑ v ∈ S i, v.weight * (log (v.abv (s.ev (sel i v) i)) - ArithmeticJacobian.step v) ≤ ε * s.H i := by
  obtain ⟨g, t, ⟨y, d, Z, _, hpay, hto⟩, E, he⟩ :=
    exists_state_interpolation hc hS hne sel hswitch (half_pos hε)
  obtain ⟨S', hS', L, hL, h⟩ := exists_admissible_extension hS (he.mono fun i hi => hi.1) hpay
  obtain ⟨T, hT, htarget, hgood⟩ := hto L hL
  filter_upwards [he, h, hgood S' hS' _ (half_pos hε),
    T.eventually_all.mpr fun z _ => s.ev_mul d z,
    J.eventually_all.mpr fun j hj => s.ev_ne_zero (hne j hj)] with i he h hg hm hn
  obtain ⟨_, hE, hold⟩ := he
  obtain ⟨hsub, hd, hnew⟩ := h
  have hloc (v : Place (s.F i)) : ∃ z ∈ T,
      (v ∈ S i →
        v.abv (s.ev (sel i v) i) ≤ v.abv (s.ev d i * s.ev z i) * exp (E i v)) ∧
      (v ∈ S' i → v ∉ S i → 1 < v.abv (s.ev d i * s.ev z i)) := by
    by_cases ha : v ∈ S' i ∧ v ∉ S i
    · obtain ⟨z, hz, hz'⟩ := hnew v ha.1 ha.2
      rw [hm z (hT hz)] at hz'
      exact ⟨z, hT hz, fun hv => (ha.2 hv).elim, fun _ _ => hz'⟩
    · obtain ⟨z, hz, hz'⟩ := htarget (sel i v)
      refine ⟨z, hz, ?_, fun hv hn => (ha ⟨hv, hn⟩).elim⟩
      rw [← hm z hz, hz']
      exact hold v
  choose z hz h₁ h₂ using hloc
  exact (accounting (z := fun v => s.ev (z v) i) hsub hd
    (fun v => hn _ (sel i v).2) h₁ h₂).trans
    ((add_le_add (hg z hz) hE).trans (le_of_eq (by ring)))

public theorem canSwitch (s : Stage) (hc : NegligibleFieldCost s.u s.H s.F) : s.CanSwitch := by
  intro I _ x J hne σ hswitch S hS ε hε
  by_cases hJ : J.Nonempty
  · -- Use a maximizing selection.
    choose z hz hmax using fun i (v : Place (s.F i)) =>
      Finset.exists_max_image J (fun j => log (v.abv (s.ev j i))) hJ
    filter_upwards [bound_selection hc hS hne hswitch hε
      (fun i v => ⟨z i v, hz i v⟩)] with i hi j hj
    exact le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hmax i v _ (hj v)) _) v.weight_pos.le) hi
  · exact Eventually.of_forall fun _ _ hj =>
      (hJ ⟨_, hj (.inf Classical.ofNonempty)⟩).elim

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
