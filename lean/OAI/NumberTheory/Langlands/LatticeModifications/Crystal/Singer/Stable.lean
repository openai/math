module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Fits
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Mean calibration limits throughout the Arena. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open Filter
open scoped BigOperators Topology

variable {I : Type*} {U : UFrame I} {L : I → Type} [∀ i, Fintype (L i)]

structure Stable (U : UFrame I) (f : (i : I) → L i → ℝ) (a : ℝ) : Prop where
  bound : ∃ M, 0 ≤ M ∧ ∀ᶠ i in U.f, ∀ l, |f i l| ≤ M
  error : Tendsto (fun i ↦ 𝔼 l, |f i l - a|) U.f (𝓝 0)

namespace Stable

variable {f g : (i : I) → L i → ℝ} {a b : ℝ}

lemma const (a : ℝ) : Stable U (fun i (_ : L i) ↦ a) a :=
  ⟨⟨_, abs_nonneg _, Eventually.of_forall fun _ _ ↦ le_rfl⟩,
    by simp⟩

lemma sub (hf : Stable U f a) (hg : Stable U g b) :
    Stable U (fun i l ↦ f i l - g i l) (a - b) := by
  obtain ⟨M, hM, hf'⟩ := hf.bound
  obtain ⟨N, hN, hg'⟩ := hg.bound
  constructor
  · refine ⟨_, add_nonneg hM hN, ?_⟩
    filter_upwards [hf', hg'] with i hi hi' l using
      (abs_sub ..).trans (add_le_add (hi l) (hi' l))
  · have h := hf.error.add hg.error
    rw [add_zero] at h
    apply squeeze_zero (fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) _ h
    intro i
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun l _ ↦ ?_
    rw [sub_sub_sub_comm]
    exact abs_sub ..

lemma mul (hf : Stable U f a) (hg : Stable U g b) :
    Stable U (fun i l ↦ f i l * g i l) (a * b) := by
  obtain ⟨M, hM, hf'⟩ := hf.bound
  obtain ⟨N, hN, hg'⟩ := hg.bound
  constructor
  · refine ⟨_, mul_nonneg hM hN, ?_⟩
    filter_upwards [hf', hg'] with i hi hi' l
    rw [abs_mul]
    exact mul_le_mul (hi l) (hi' l) (abs_nonneg _) hM
  · have h := (hf.error.mul_const N).add (hg.error.const_mul |a|)
    rw [zero_mul, mul_zero, add_zero] at h
    refine squeeze_zero' (.of_forall fun _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_ h
    filter_upwards [hg'] with i hi
    rw [Finset.expect_mul, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun l _ ↦ ?_
    apply (abs_sub_le _ (a*g i l) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    gcongr
    exact hi l

lemma prod {κ : Type*} (s : Finset κ) {f : (i : I) → L i → κ → ℝ} {a : κ → ℝ}
    (h : ∀ k, Stable U (fun i l ↦ f i l k) (a k)) :
    Stable U (fun i l ↦ ∏ k ∈ s, f i l k) (∏ k ∈ s, a k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (U := U) (L := L) 1)
  | insert k s hk ih => simpa only [Finset.prod_insert hk] using (h k).mul ih

lemma mean (hf : Stable U f a) (hne : ∀ᶠ i in U.f, Nonempty (L i)) :
    Tendsto (fun i ↦ 𝔼 l, f i l) U.f (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hf.error
  filter_upwards [hne] with i hi
  simpa [Finset.expect_sub_distrib] using
    (Finset.abs_expect_le Finset.univ (fun l ↦ f i l - a))

lemma cap (hf : Stable U f a)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ l, g i l ≤ f i l + ε)
    (hne : ∀ᶠ i in U.f, Nonempty (L i)) :
    Stable U (fun i l ↦ max (g i l) a) a := by
  obtain ⟨M, hM, hf'⟩ := hf.bound
  constructor
  · refine ⟨M + 1 + |a|, by positivity, ?_⟩
    filter_upwards [hf', h 1 zero_lt_one] with i hi hi' l
    have hu := (hi' l).trans (add_le_add ((le_abs_self _).trans (hi l)) le_rfl)
    rw [abs_le]
    exact ⟨le_max_of_le_right (by linarith [neg_le_abs a]),
      max_le (by linarith [abs_nonneg a]) (by linarith [le_abs_self a])⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hne, h _ (half_pos he), hf.error.eventually (gt_mem_nhds (half_pos he))]
      with i hi hg hf
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)]
    calc
      _ ≤ 𝔼 l, (|f i l - a| + ε / 2) := by
        refine Finset.expect_le_expect fun l _ ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right ..)), sub_le_iff_le_add]
        exact max_le (by linarith [hg l, le_abs_self (f i l - a)]) (by
          linarith [abs_nonneg (f i l - a)])
      _ < _ := by
        rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
        change (𝔼 l, |f i l - a|) < ε / 2 at hf
        linarith

end Stable

structure Capped (U : UFrame I) (f : I → ℝ) (a : ℝ) : Prop where
  tends : Tendsto f U.f (𝓝 (U.f.limUnder f))
  cap : U.f.limUnder f ∈ Set.Icc 0 a

namespace Capped

variable {f g : I → ℝ} {a : ℝ}

lemma of_le (hg : Tendsto g U.f (𝓝 a))
    (h : ∀ᶠ i in U.f, f i ∈ Set.Icc 0 (g i)) : Capped U f a := by
  have hb : ∀ᶠ i in U.f, f i ∈ Set.Icc 0 (a+1) := by
    filter_upwards [h, hg.eventually (ge_mem_nhds (show a < a+1 by linarith))]
      with i hi hi' using ⟨hi.1, hi.2.trans hi'⟩
  obtain ⟨l, hl, ht⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map f)
    (le_principal_iff.mpr hb)
  change Tendsto f U.f (𝓝 l) at ht
  constructor
  · rw [ht.limUnder_eq]; exact ht
  · rw [ht.limUnder_eq]
    exact ⟨hl.1, le_of_tendsto_of_tendsto ht hg (h.mono fun _ hi ↦ hi.2)⟩

lemma of_cap {r : (i : I) → L i → ℝ} (hr : Stable U (fun i l ↦ max (r i l) a) a)
    (hne : ∀ᶠ i in U.f, Nonempty (L i)) (hg : Tendsto g U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, f i ∈ Set.Icc 0 ((𝔼 l, r i l) + g i)) :
    Capped U f a := by
  have ht := (hr.mean hne).add hg
  rw [add_zero] at ht
  exact of_le ht (h.mono fun i hi ↦ ⟨hi.1, hi.2.trans
    (add_le_add (Finset.expect_le_expect fun _ _ ↦ le_max_left ..) le_rfl)⟩)

end Capped
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
