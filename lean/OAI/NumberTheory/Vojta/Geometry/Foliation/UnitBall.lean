module

public import OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity

/-!
# Multilinear estimates from unit-ball estimates
-/

open Filter Topology
namespace OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, Module K (E i)] {p : ∀ i, UltrametricSeminorm v (E i)}


public lemma multilinear_bound (hs : ∀ i, (p i).Strict)
    {F : Type} [AddCommGroup F] [Module K F] (q : F → ℝ)
    (hz : q 0 = 0) (hsq : ∀ a : K, ∀ y, q (a • y) = v a * q y)
    (t : MultilinearMap K E F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → q (t x) ≤ C)
    (x) : q (t x) ≤ C * ∏ i, p i (x i) := by
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    rw [t.map_coord_zero i hi, hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun i _ ↦ (p i).nonneg _)
  push Not at he
  have ht : Tendsto (fun c ↦ C * ∏ i, c * p i (x i))
      (𝓝[>] (1 : ℝ)) (𝓝 (C * ∏ i, p i (x i))) := by
    have : Continuous (fun c ↦ C * ∏ i, c * p i (x i)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      fun_prop
    simpa only [one_mul] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1) (this.tendsto 1)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  choose a ha hb using fun i ↦ hs i _ (he i) c hc
  have pa i : 0 < v (a i) := by nlinarith [ha i, hb i]

  have hb' : q (t x) ≤ (∏ i, v (a i)) * C := by
    rw [← inv_mul_le_iff₀ (Finset.prod_pos fun i _ ↦ pa i),
      ← map_prod, ← map_inv₀, ← Finset.prod_inv_distrib, ← hsq, ← t.map_smul_univ]
    refine h _ (fun i ↦ ?_)
    rw [UltrametricSeminorm.smul, map_inv₀, inv_mul_le_iff₀ (pa i), mul_one]
    exact ha i
  refine hb'.trans ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ (pa i).le)
    (fun i _ ↦ (hb i).le)) hC

public lemma multilinear_bound_scalar (hs : ∀ i, (p i).Strict)
    (t : MultilinearMap K E K) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, (∀ i, p i (x i) ≤ 1) → v (t x) ≤ C)
    (x) : v (t x) ≤ C * ∏ i, p i (x i) :=
  multilinear_bound hs v (map_zero _) (map_mul _) t C hC h x

end OAI.NumberTheory.Vojta.Geometry.UltrametricSeminorm
