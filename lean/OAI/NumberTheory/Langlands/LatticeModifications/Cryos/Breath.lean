module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Approximation by coordinate functionals. For WT bounded stamp-income convergence. -/

noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open LinearMap

theorem dual_approx {E : Type*} [AddCommGroup E] [Module ℂ E]
    (m : Seminorm ℂ E)
    (F : Submodule ℂ (E →ₗ[ℂ] ℂ)) (χ : E →ₗ[ℂ] ℂ)
    (cont : ∀ l : Filter E, (∀ᶠ x in l, m x ≤ 1) →
      (∀ f ∈ F, ∀ᶠ x in l, f x = 0) → Tendsto χ l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ F, ∀ x, ‖χ x - g x‖ ≤ ε * m x := by
  classical
  let K (s : Finset F) := ⨅ f : s, ker f.val.val
  obtain ⟨s, hs⟩ : ∃ s : Finset F, ∀ x ∈ K s, m x ≤ 1 → ‖χ x‖ < ε := by
    by_contra! h
    choose x hx hm hχ using h
    have t := cont (map x atTop) (eventually_map.2 (Eventually.of_forall hm))
      (by
        intro f hf
        apply eventually_map.2
        filter_upwards [eventually_ge_atTop ({⟨f, hf⟩} : Finset F)] with s hs
        exact (Submodule.mem_iInf _).mp (hx s) ⟨⟨f, hf⟩, hs (Finset.mem_singleton_self _)⟩)
    have := Metric.tendsto_nhds.mp t ε hε
    obtain ⟨i, hi⟩ := (eventually_map.1 this).exists
    simp only [dist_zero_right, not_lt_of_ge (hχ i)] at hi
  -- Thus χ is small on a common kernel of finitely many tests.
  obtain ⟨y, hy, hm⟩ := Module.Dual.exists_extension_of_le_seminorm
    (K s) (χ.domRestrict _) (p := ε.toNNReal • m) <| by
      rintro ⟨x, hx⟩
      change ‖χ x‖ ≤ ε.toNNReal.val * m x
      rw [show ε.toNNReal.val = ε from Real.coe_toNNReal _ hε.le]
      by_contra! hh
      have hpos := (mul_nonneg hε.le (apply_nonneg m x)).trans_lt hh
      let c := Complex.ofReal (ε / ‖χ x‖)
      have hc : ‖c‖ = ε / ‖χ x‖ := Complex.norm_of_nonneg (div_pos hε hpos).le
      have := hs _ ((K s).smul_mem c hx) (by
        rw [map_smul_eq_mul, hc, div_mul_eq_mul_div, div_le_one hpos]
        exact hh.le)
      rw [map_smul, norm_smul, hc, div_mul_cancel₀ _ hpos.ne'] at this
      exact lt_irrefl _ this
  refine ⟨χ - y, ?_, fun x ↦ ?_⟩
  · refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range fun f : s ↦ f.val.val) ≤ F)
      (mem_span_of_iInf_ker_le_ker fun x hx ↦ mem_ker.mpr (sub_eq_zero.mpr (hy ⟨x, hx⟩).symm))
    rintro _ ⟨f, rfl⟩
    exact f.val.property
  rw [LinearMap.sub_apply, sub_sub_cancel, ← Real.coe_toNNReal ε hε.le]
  exact hm x

variable {X : Type*}

def lOne {v : X → ℝ} (hv : ∀ i, 0 ≤ v i) : Seminorm ℂ (X →₀ ℂ) where
  toFun x := x.sum fun i a ↦ ‖a‖ * v i
  map_zero' := by simp
  neg' x := by simp [Finsupp.sum]
  add_le' x y := by
    classical
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
        Finsupp.sum_of_support_subset x Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset y Finset.subset_union_right _ (by simp),
        ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hv i)
  smul' _ _ := by
    rw [Finsupp.sum_smul_index (by simp)]
    simp [Finsupp.sum, mul_assoc, Finset.mul_sum]

open Finsupp

/-- If vanishing under the tests implies convergence to zero also in χ,
on weighted L¹-unit ball, then χ is approximable. -/
public theorem breath (v : X → ℝ) (hv : ∀ i, 0 ≤ v i)
    (F : Submodule ℂ (X → ℂ)) (χ : X → ℂ)
    (cont : ∀ l : Filter (X →₀ ℂ),
      (∀ᶠ x in l, x.sum (fun i a ↦ ‖a‖ * v i) ≤ 1) →
      (∀ f ∈ F, ∀ᶠ x in l, linearCombination ℂ f x = 0) →
      Tendsto (linearCombination ℂ χ) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ F, ∀ i, ‖χ i - f i‖ ≤ ε * v i := by
  obtain ⟨_, ⟨f, hf, rfl⟩, b⟩ := dual_approx (lOne hv)
    (F.map (bilinearCombination ℂ ℂ)) (linearCombination ℂ χ)
    (fun l hm h ↦ cont l hm (fun f hf ↦ h _ ⟨f, hf, rfl⟩)) hε
  refine ⟨f, hf, fun i ↦ ?_⟩
  specialize b (single i 1)
  change ‖linearCombination ℂ χ _ - linearCombination ℂ f _‖ ≤
    ε * (single i (1 : ℂ)).sum (fun j a ↦ ‖a‖ * v j) at b
  simpa using b

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
