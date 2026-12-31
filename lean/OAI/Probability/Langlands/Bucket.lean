module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Buckets and prices

The arithmetic of assigning extra-slot counts in weighted separation.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open Set Filter Topology Real

set_option backward.isDefEq.respectTransparency.types false in
inductive Mode
  | score | bit
  deriving Fintype

def price (m : Mode) (x : ℝ) : ℝ :=
  match m with
  | .score => 4 * x / (1 + x)
  | .bit => (2 / π) * arctan (√x)

def cap (m : Mode) : ℝ :=
  match m with
  | .score => 4
  | .bit => 1

def charge (D k : ℕ) (p : ℝ) := log (k/p) / log D

variable {ε x : ℝ}

theorem price_nonneg (m : Mode) (hx : 0 ≤ x) : 0 ≤ price m x := by
  cases m <;> simp only [price] <;> positivity

theorem charge_nonneg {D k : ℕ} {p : ℝ} (hD : 1 < D) (hk : 0 < k)
    (hp : 0 < p) (hp' : p ≤ 1) : 0 ≤ charge D k p :=
  div_nonneg (log_nonneg ((one_le_div hp).mpr (hp'.trans (by exact_mod_cast hk))))
    (log_nonneg (by exact_mod_cast hD.le))

private theorem large (m : Mode) : Tendsto (price m) atTop (𝓝 (cap m)) := by
  cases m with
  | bit =>
    have h := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have k := (h.comp tendsto_sqrt_atTop).const_mul (2 / π)
    rw [show 2 / π * (π/2) = 1 by field_simp] at k
    exact k
  | score =>
    have h : Tendsto (fun x : ℝ => 1 + x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    have k := (tendsto_const_nhds (x := (4:ℝ))).sub
      ((tendsto_const_nhds (x := (4:ℝ))).div_atTop h)
    rw [sub_zero] at k
    refine k.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    change 4 - 4 / (1+x) = 4*x/(1+x)
    field_simp
    ring

private theorem uc (R : ℝ) :
    UniformContinuousOn (fun x m => price m x) (Icc 0 R) := by
  apply isCompact_Icc.uniformContinuousOn_of_continuous
  rw [continuousOn_pi]
  rintro (_|_) <;> simp only [price]
  · exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun x hx => by have := hx.1; positivity)
  · fun_prop

/-- Price discretization on a finite mesh. Bucket t corresponds to t+1 slots. -/
def Mesh (ε : ℝ) (j T : ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    (∀ m, cap m ≤ price m x + ε) ∨
    ∃ t : Fin T, (j + 1 : ℝ) * x + 1 ≤ t.val ∧
      ∀ m, price m ((t.val + 1 : ℝ) / j) ≤ price m x + ε

theorem mesh_exists (hε : 0 < ε) : ∃ j : ℕ, 0 < j ∧ ∃ T, Mesh ε j T := by
  have he : ∀ᶠ x in atTop, ∀ m, cap m ≤ price m x + ε := by
    rw [eventually_all]
    intro m
    filter_upwards [(large m).eventually
      (le_mem_nhds (show cap m - ε < cap m by linarith))] with x hx
    exact sub_le_iff_le_add.mp hx
  obtain ⟨R, hlarge⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and he)
  have hR := (hlarge R le_rfl).1
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp (uc (R+1)) ε hε
  have hp : 0 < min δ 1 := lt_min hd one_pos
  obtain ⟨j, hj⟩ := exists_nat_gt ((R+3)/min δ 1)
  have jp : (0:ℝ) < j := lt_trans (by positivity) hj
  rw [div_lt_iff₀ hp] at hj
  refine ⟨j, by exact_mod_cast jp, ⌈(j + 1 : ℝ)*R+1⌉₊ + 1, ?_⟩
  intro x hx
  rcases le_total R x with hr|hr
  · exact .inl (hlarge x hr).2
  right
  let t := ⌈(j + 1 : ℝ)*x+1⌉₊
  have ht : (j + 1 : ℝ)*x+1 ≤ t := Nat.le_ceil _
  have hu : (t : ℝ) < (j + 1 : ℝ)*x+1+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨⟨t, Nat.lt_succ_of_le (Nat.ceil_le_ceil (by gcongr))⟩, ht, ?_⟩
  let y := (t + 1 : ℝ) / j
  have hxy : x ≤ y := (le_div_iff₀ jp).mpr (by linarith)
  have hdist : y - x ≤ min δ 1 :=
    sub_le_iff_le_add.mpr ((div_le_iff₀ jp).mpr (by linarith))
  obtain ⟨hdist, h1⟩ := le_min_iff.mp hdist
  have h := hδ y ⟨by linarith, by linarith⟩ x ⟨hx, by linarith⟩
    (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)])
  intro m
  have hm : |price m y - price m x| ≤ ε := (dist_le_pi_dist _ _ m).trans h
  change price m y ≤ _
  linarith [(abs_le.mp hm).2]

/-- Eligibility for a width bucket follows from the mesh relation. -/
theorem width_le {D k M j b t : ℕ} {p : ℝ}
    (hD : 1 < D) (hk : 0 < k) (hp : 0 < p) (hp' : p ≤ 1)
    (hd : D ≤ M^(j+1)) (hb : b ≤ M)
    (ht : (j + 1 : ℝ) * charge D k p + 1 ≤ t) :
    ((b*k : ℕ) : ℝ) ≤ ↑(M^t : ℕ) * p := by
  have hm : (1:ℝ) < M := by
    have : 1 < M := by
      by_contra! h
      exact (hD.trans_le hd).not_ge (pow_le_one₀ (Nat.zero_le _) h)
    exact_mod_cast this
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (show (b : ℝ) ≤ M by exact_mod_cast hb)
    (Nat.cast_nonneg k)) ?_
  rw [← div_le_iff₀ hp, mul_div_assoc,
    ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  have h := log_le_log (show (0 : ℝ) < D by positivity)
    (show (D : ℝ) ≤ (M : ℝ)^(j+1) by exact_mod_cast hd)
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h
  have e : charge D k p * log D = log (k/p) :=
    div_mul_cancel₀ _ (log_pos (by exact_mod_cast hD)).ne'
  linarith only [mul_le_mul_of_nonneg_left h (charge_nonneg hD hk hp hp'),
    mul_le_mul_of_nonneg_right ht (log_nonneg hm.le), e]

/-- From a possibly infinite family with a weight budget, the demands
eligible for a bucket fit into a finite list with total width bounded.
Here w already includes any padding width factor. -/
theorem eligible {I : Type*} (N : ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (p : I → ℝ) (hp : ∀ s : Finset I, ∑ i ∈ s, p i ≤ 1) :
    ∃ s : Finset I, ∑ i ∈ s, w i ≤ N ∧ ∀ i, ↑(w i) ≤ N * p i → i ∈ s := by
  let E := {i | ↑(w i) ≤ N * p i}
  have bound (s : Finset I) (hs : (s : Set I) ⊆ E) : ∑ i ∈ s, w i ≤ N := by
    have : ∑ i ∈ s, (w i : ℝ) ≤ ∑ i ∈ s, (N : ℝ) * p i :=
      Finset.sum_le_sum fun i hi => hs hi
    rw [← Finset.mul_sum] at this
    exact_mod_cast this.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (hp _))
  have h : E.Finite := by
    by_contra hn
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq hn (N+1)
    have h : s.card ≤ N := by
      simpa using (Finset.sum_le_sum (f := fun _ => 1) (fun i _ => hw i)).trans (bound s hs)
    omega
  exact ⟨h.toFinset, bound _ (by simp), fun _ hi => h.mem_toFinset.mpr hi⟩

/-- Choose slot size `2^L`. Fit at least B blocks to minimize padding loss,
yet keep number of blocks (plus one) ≤ slot size. Any eventual condition
on L can be imposed simultaneously. -/
theorem slot_exists {j B : ℕ} (hj : 0 < j) (hB : 0 < B) {P : ℕ → Prop}
    (hP : ∀ᶠ L in atTop, P L) :
    ∀ᶠ D : ℕ in atTop, ∃ L, P L ∧
      B ≤ D / (2^L)^j ∧ D / (2^L)^j + 1 ≤ 2^L ∧ D ≤ (2^L)^(j+1) := by
  have hlarge : ∀ᶠ L : ℕ in atTop, 2^j * B ≤ 2^L :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop _)
  obtain ⟨l, hl⟩ := eventually_atTop.mp (hP.and hlarge)
  filter_upwards [eventually_ge_atTop ((2^j)^l * B)] with D hD
  have h : (2^j)^l ≤ D/B := (Nat.le_div_iff_mul_le hB).mpr hD
  obtain ⟨L, h₁, h₂⟩ := exists_nat_pow_near ((show 1 ≤ (2^j)^l by exact Nat.succ_le_of_lt (by positivity)).trans h)
    (show 1 < 2^j from one_lt_pow₀ (by decide) hj.ne')
  have hlL : l ≤ L := by
    by_contra! hn
    exact (h.trans_lt h₂).not_ge (pow_le_pow_right₀ (Nat.succ_le_of_lt (by positivity)) hn)
  obtain ⟨hp, hm⟩ := hl L hlL
  rw [pow_succ] at h₂
  rw [pow_right_comm 2 j L] at h₁ h₂
  rw [Nat.le_div_iff_mul_le hB, mul_comm] at h₁
  rw [Nat.div_lt_iff_lt_mul hB, mul_assoc] at h₂
  have hlt : D < (2^L)^j * 2^L := h₂.trans_le (by gcongr)
  refine ⟨L, hp, (Nat.le_div_iff_mul_le (by positivity)).mpr h₁, ?_, by rw [pow_succ]; exact hlt.le⟩
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])

/-- Round dual weights down to request counts in one bucket. If total available
width is N and total request width is at most ε N/4, the weighted cost is within
ε (after normalization) of the allocated one. -/
theorem round_bucket {I : Type*} [Fintype I] (N : ℕ) (hN : 0 < N)
    (k : I → ℕ) (hk : ∀ i, 0 < k i)
    (hk' : 4 * ∑ i, (k i : ℝ) ≤ N * ε)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ n : I → ℕ, ∑ i, n i * k i ≤ N ∧
      ∀ (c : I → ℝ), (∀ i, c i ≤ 4) → ∀ p : ℝ,
        ∑ i, (n i : ℝ) * k i * c i ≤ N * p →
        ∑ i, w i * (c i - (p + ε)) ≤ 0 := by
  let W := ∑ i, w i
  rcases (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hw i)).eq_or_lt with h | h
  · have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp h.symm
    simp only [Finset.mem_univ, true_implies] at e
    exact ⟨fun _ => 0, by simp, by intros; simp [e]⟩
  change 0 < W at h
  let r := N / W
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr hN) h
  have total : ∑ i, r * w i = N := by
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ h.ne'
  let n := fun i => ⌊r * w i / k i⌋₊
  have small (i) : n i * (k i : ℝ) ≤ r * w i :=
    (le_div_iff₀ (Nat.cast_pos.mpr (hk i))).mp
      (Nat.floor_le (div_nonneg (mul_nonneg hr.le (hw i)) (Nat.cast_nonneg _)))
  refine ⟨n, ?_, ?_⟩
  · exact_mod_cast (Finset.sum_le_sum (fun i _ => small i)).trans total.le
  intro c hc p hp
  have est (i) : r * w i * c i ≤ (n i : ℝ)*k i*c i + 4*k i := by
    have hi : r * w i < ((n i : ℝ)+1)*k i :=
      (div_lt_iff₀ (Nat.cast_pos.mpr (hk i))).mp (Nat.lt_floor_add_one _)
    linarith only [hi, mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr (small i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => est i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  apply nonpos_of_mul_nonpos_right _ hr
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total]
  linarith

end OAI.Probability.Langlands.WeightedSep
