module

public import OAI.NumberTheory.Langlands.SampleSet
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.TraceSample

/-!
# Small local moment gives a sample with smaller exponent
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter Finset Topology PNT Real

variable {S : Set (FinPlace ℚ)}

lemma make_sample
    (h : Tendsto (fun t => missingMass S t (1/2)) atTop (𝓝 0)) :
    SampleSet S Nat.cast := by
  let f (q : FinPlace ℚ) := log q.q / q.q
  have pos q : 0 ≤ f q :=
    div_nonneg ((ideals ℚ).L_pos q).le ((ideals ℚ).pos q).le
  have step (R : ℝ) :
      Tendsto (fun t => missingMass S t R) atTop (𝓝 0) →
      Tendsto (fun t => missingMass S t (2*R)) atTop (𝓝 0) := by
    classical
    intro t
    have g := (t.comp (tendsto_atTop_add_const_right _ (-R) tendsto_id)).add
      (t.comp (tendsto_atTop_add_const_right _ R tendsto_id))
    rw [add_zero] at g
    refine squeeze_zero (fun _ => missingMass_nonneg ..) (fun u => ?_) g
    dsimp only [Function.comp_apply, id_eq]
    rw [missingMass_eq_sum, missingMass_eq_sum, missingMass_eq_sum,
      ← sum_union_inter]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun v _ => pos v))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => pos v)
    intro q hq
    rw [mem_missingWindow, Set.mem_Icc] at hq
    rw [mem_union, mem_missingWindow, mem_missingWindow, Set.mem_Icc, Set.mem_Icc]
    grind
  have two (n : ℕ) : Tendsto (fun t => missingMass S t (2 ^ n)) atTop (𝓝 0) := by
    induction n with
    | zero => simpa using step _ h
    | succ n ih => simp_rw [pow_succ']; exact step _ ih
  refine ⟨fun q _ => q.q_rat, tendsto_natCast_atTop_atTop, fun R _ => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  refine squeeze_zero (fun _ => missingMass_nonneg ..) (fun t => ?_)
    ((two n).comp tendsto_natCast_atTop_atTop)
  rw [Function.comp_apply, missingMass_eq_sum, missingMass_eq_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => pos v)
  intro q hq
  rw [mem_missingWindow, Set.mem_Icc] at *
  grind

public theorem thin {a b : ℝ} (ha : 0 ≤ a) (save : b < a)
    {w : FinPlace ℚ → ℝ} (hw : ∀ q, 0 ≤ w q)
    (h : ∀ᶠ T in atTop, (ideals ℚ).mass w (Set.Icc T (T+1)) ≤ exp (b*T)) :
    SampleSet {q | w q ≤ (q.q : ℝ) ^ a} Nat.cast := by
  let S := {q | w q ≤ (q.q : ℝ) ^ a}
  have t : Tendsto (fun u : ℝ => u - 1/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply make_sample
  refine squeeze_zero' (Eventually.of_forall fun _ => missingMass_nonneg ..) ?_
    (tendsto_exp_atBot.comp (t.const_mul_atTop_of_neg (sub_neg.mpr save)))
  filter_upwards [t.eventually h] with u hu
  change missingMass S u (1/2) ≤ exp ((b-a)*(u-1/2))
  rw [sub_mul, exp_sub, le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ hu
  unfold missingMass Size.mass
  rw [sum_mul, show u - 1/2 + 1 = u + 1/2 by ring]
  refine sum_le_sum fun q hq => ?_
  rw [smul_eq_mul, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg ((ideals ℚ).L_pos q).le ((ideals ℚ).pos q).le)
  dsimp only
  split
  · next h =>
    rw [one_mul]
    refine le_trans ?_ (le_of_not_ge (show ¬ w q ≤ _ from h.2))
    rw [rpow_def_of_pos (show (0:ℝ) < q.q from (ideals ℚ).pos q), mul_comm _ a]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (((ideals ℚ).mem_window bddAbove_Icc).mp hq).1 ha)
  · simpa using hw q

public theorem sample_all {I : Type} [Finite I] (P : I → FinPlace ℚ → Prop)
    (h : ∀ i, SampleSet {q | P i q} Nat.cast) :
    SampleSet {q | ∀ i, P i q} Nat.cast := by
  classical
  cases nonempty_fintype I
  suffices ∀ s : Finset I, SampleSet {q | ∀ i ∈ s, P i q} Nat.cast by
    simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true]
    exact SampleSet.of_degreeOne tendsto_natCast_atTop_atTop (fun q _ => q.q_rat) univ_mem
  | insert i s _ ih =>
    simpa [Set.ofPred_and] using (h i).inter ih

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
