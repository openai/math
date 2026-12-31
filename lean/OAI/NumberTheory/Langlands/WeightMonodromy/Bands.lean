module

public import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.FinPlace.OverPrime
import Mathlib.NumberTheory.Chebyshev

/-!
# An illustrative sparse sample

P7 constituents, ss:sampling and ss:sample-sizes (first paragraph).
Recall also `SampleSet.shrink` (removing finite exceptions from samples).
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Bands

open _root_.Filter Topology Real Asymptotics

variable (F : Type) [Field F] [NumberField F]

/-- Degree-one places in the bands. -/
def places (j₀ : ℕ) : Set (FinPlace F) :=
  {v | v.q = v.p.val ∧ ∃ j ≥ j₀, |log v.q - 2 ^ j| ≤ j}

/-- Sampling hypotheses (on places). -/
theorem sample (j₀ : ℕ) :
    SampleSet (places F j₀) (fun j => 2 ^ j) ∧
    Monotone (fun j : ℕ => (2 : ℝ) ^ j) ∧
    (fun j : ℕ => (2 : ℝ) ^ (j + 1)) =o[atTop] (fun j => ((2 : ℝ) ^ j) ^ 2) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 from one_lt_two)
  refine ⟨⟨fun _ h => h.1, ht, fun R _ => tendsto_const_nhds.congr' ?_⟩,
    (pow_right_strictMono₀ one_lt_two).monotone, ?_⟩
  · filter_upwards [eventually_ge_atTop j₀,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with j hj hR
    rw [missingMass_eq_sum]
    symm
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨⟨hm, hp⟩, hd, hn⟩ := mem_missingWindow.mp hv
    exact (hn ⟨hd, j, hj, le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) hR⟩).elim
  · apply isLittleO_of_tendsto (by simp)
    refine (tendsto_const_nhds.div_atTop ht (a := (2 : ℝ))).congr fun j => ?_
    rw [pow_succ]
    field_simp

private noncomputable def C : ℝ :=
  Module.finrank ℚ F * (log 4 * exp 1)

private lemma c_nonneg : 0 ≤ C F := by
  have := log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
  unfold C
  positivity

variable {F}

private lemma q_one (v : FinPlace F) : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
private lemma q_pos (v : FinPlace F) : 0 < (v.q : ℝ) := zero_lt_one.trans (q_one v)

private lemma theta (s : Finset (FinPlace F)) (x : ℝ) (hx : 0 ≤ x)
    (hd : ∀ v ∈ s, v.q = v.p.val) (h : ∀ v ∈ s, (v.q : ℝ) ≤ x) :
    ∑ v ∈ s, log v.q ≤ Module.finrank ℚ F * (log 4 * x) := by
  have him : ∀ v ∈ s, v.q ∈ Nat.primesLE ⌊x⌋₊ := fun v hv =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (h v hv), by rw [hd v hv]; exact v.p.prop⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx)
    (by positivity))
  rw [Chebyshev.theta_eq_sum_primesLE, ← Finset.sum_fiberwise_of_maps_to' him
    (fun p => log p), Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr := (Nat.mem_primesLE.mp hp).2
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (log_nonneg (by exact_mod_cast hpr.one_lt.le))
  rw [Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (FinPlace.card_placesOver_le F ⟨p, hpr⟩)
  intro v hv
  obtain ⟨hv, eq⟩ := Finset.mem_filter.mp hv
  exact (FinPlace.mem_placesOver ..).mpr (Subtype.ext ((hd v hv).symm.trans eq))

private lemma mass_one (s : Finset (FinPlace F)) (a : ℝ)
    (hd : ∀ v ∈ s, v.q = v.p.val)
    (h : ∀ v ∈ s, log v.q ∈ Set.Icc a (a + 1)) :
    ∑ v ∈ s, log v.q / v.q ≤ C F := by
  calc
    _ ≤ ∑ v ∈ s, log v.q / exp a := Finset.sum_le_sum fun v hv =>
      div_le_div_of_nonneg_left (log_nonneg (q_one v).le) (exp_pos _)
        ((le_log_iff_exp_le (q_pos v)).mp (h v hv).1)
    _ ≤ Module.finrank ℚ F * (log 4 * exp (a + 1)) / exp a := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (theta s _ (exp_pos _).le hd fun v hv =>
        (log_le_iff_le_exp (q_pos v)).mp (h v hv).2) (exp_pos _).le
    _ = C F := by
      rw [exp_add, C]
      field_simp

private lemma mass (s : Finset (FinPlace F)) (a : ℝ) (n : ℕ)
    (hd : ∀ v ∈ s, v.q = v.p.val)
    (h : ∀ v ∈ s, log v.q ∈ Set.Icc a (a + n)) :
    ∑ v ∈ s, log v.q / v.q ≤ (n + 1) * C F := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    refine mass_one s a hd fun v hv => ⟨(h v hv).1, (h v hv).2.trans ?_⟩
    simp
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not s (fun v => log v.q ≤ a + n),
      Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih _ (fun v hv => hd v (Finset.mem_filter.mp hv).1) ?_)
      (mass_one _ (a + n) (fun v hv => hd v (Finset.mem_filter.mp hv).1) ?_)
    · intro v hv
      obtain ⟨hv, ht⟩ := Finset.mem_filter.mp hv
      exact ⟨(h v hv).1, ht⟩
    · intro v hv
      obtain ⟨hv, ht⟩ := Finset.mem_filter.mp hv
      exact ⟨le_of_not_ge ht, by simpa [add_assoc] using (h v hv).2⟩

private noncomputable def major (F : Type) [Field F] [NumberField F] (j : ℕ) : ℝ :=
  (2 * j + 1) * C F / (2 ^ j / 2)

private lemma band (s : Finset (FinPlace F)) (j : ℕ)
    (hd : ∀ v ∈ s, v.q = v.p.val)
    (h : ∀ v ∈ s, |log v.q - 2 ^ j| ≤ j) :
    ∑ v ∈ s, 1 / (v.q : ℝ) ≤ major F j := by
  have hj : 2 * (j : ℝ) ≤ 2 ^ j := by
    cases j with
    | zero => norm_num
    | succ k =>
      rw [pow_succ, mul_comm _ 2]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast
        (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k)))) (by norm_num)
  have hm := mass s (2 ^ j - j) (2 * j) hd (fun v hv => by
    obtain ⟨hl, hu⟩ := abs_le.mp (h v hv)
    push_cast
    exact ⟨by linarith, by linarith⟩)
  push_cast at hm
  rw [major, le_div_iff₀' (by positivity), Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hm
  intro v hv
  rw [← mul_div_assoc, mul_one]
  refine div_le_div_of_nonneg_right ?_ (q_pos v).le
  linarith [(abs_le.mp (h v hv)).1]

variable (F)

private lemma major_summable : Summable (major F) := by
  have h : ‖(2 : ℝ)⁻¹‖ < 1 := by norm_num
  refine ((((summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 2).add
    (summable_geometric_of_norm_lt_one h)).mul_right (C F * 2)).congr fun j => ?_
  rw [major, div_div_eq_mul_div, inv_pow]
  ring

/-- Summability of reciprocal norms. -/
theorem summable (j₀ : ℕ) :
    Summable fun v : places F j₀ => 1 / (v.val.q : ℝ) := by
  choose g _ hg using fun v : places F j₀ => v.prop.2
  refine summable_of_sum_le (c := ∑' j, major F j)
    (fun _ => by change 0 ≤ 1 / _; positivity) fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image g)
    (fun v hv => Finset.mem_image_of_mem g hv)]
  refine le_trans ?_ ((major_summable F).sum_le_tsum (s.image g)
    (fun j _ => by have := c_nonneg F; unfold major; positivity))
  refine Finset.sum_le_sum fun j _ => ?_
  let e : places F j₀ ↪ FinPlace F := ⟨Subtype.val, Subtype.val_injective⟩
  erw [← Finset.sum_map _ e (fun v => 1 / (v.q : ℝ))]
  apply band
  · intro v hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv
    exact v.prop.1
  · intro v hv
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hv
    rw [← (Finset.mem_filter.mp hv').2]
    exact hg v

/-- Dirichlet density zero. -/
theorem density (j₀ : ℕ) :
    (∀ s : ℝ, 1 < s → Summable fun v : places F j₀ => 1 / (v.val.q : ℝ) ^ s) ∧
    Tendsto (fun s : ℝ => (∑' v : places F j₀, 1 / (v.val.q : ℝ) ^ s) / -log (s - 1))
      (𝓝[>] 1) (𝓝 0) := by
  have h (s : ℝ) (hs : 1 < s) (v : places F j₀) :
      1 / (v.val.q : ℝ) ^ s ≤ 1 / (v.val.q : ℝ) :=
    one_div_le_one_div_of_le (q_pos _) (by
      simpa using Real.rpow_le_rpow_of_exponent_le (q_one v.val).le hs.le)
  have sm (s : ℝ) (hs : 1 < s) :=
    (summable F j₀).of_nonneg_of_le (fun _ => by positivity) (h s hs)
  refine ⟨sm, ?_⟩
  have ht : Tendsto (fun s : ℝ => -log (s - 1)) (𝓝[>] 1) atTop := by
    have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hid.sub_const 1
      · filter_upwards [self_mem_nhdsWithin] with s hs using show 0 < s - 1 from sub_pos.mpr hs
    exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hsub)
  refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop ht
    (a := ∑' v : places F j₀, 1 / (v.val.q : ℝ)))
  · filter_upwards [ht.eventually (eventually_ge_atTop 0)] with _ ht
    exact div_nonneg (tsum_nonneg (fun _ => by positivity)) ht
  · filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_ge_atTop 0)] with s hs ht
    exact div_le_div_of_nonneg_right
      ((sm s hs).tsum_le_tsum (h s hs) (summable F j₀)) ht

end OAI.NumberTheory.Langlands.WeightMonodromy.Bands
