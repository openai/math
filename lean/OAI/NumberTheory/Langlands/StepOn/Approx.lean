module

public import OAI.NumberTheory.Langlands.StepRegular
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Approximation by step sampling

On a bounded interval, a.e. convergence in a Polish target by sampling the
original function. Can respect given step data, stay away from a given null
set, and guarantee that all samples are spatially close.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands


namespace StepOn

open scoped ENNReal

variable {E : Type*} [MetricSpace E] {f : ℝ → E}

private lemma modulus {K : Set (ℝ × E)} (hc : IsCompact K)
    (h : K ⊆ {x | x.2 = f x.1}) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x.1 y.1 < δ → dist x.2 y.2 < ε := by
  let S := (K ×ˢ K) ∩ {p | ε ≤ dist p.1.2 p.2.2}
  have cs : IsCompact S := (hc.prod hc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  let D := (fun p : (ℝ × E) × ℝ × E ↦ dist p.1.1 p.2.1) '' S
  have cd : IsClosed D := (cs.image (by fun_prop)).isClosed
  have h0 : (0 : ℝ) ∈ Dᶜ := by
    rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, e⟩
    have e1 : x.1 = y.1 := dist_eq_zero.mp e
    have e2 : x.2 = y.2 := (show x.2 = f x.1 from h hx).trans
      ((congrArg f e1).trans (show y.2 = f y.1 from h hy).symm)
    change ε ≤ dist x.2 y.2 at hxy
    rw [e2, dist_self] at hxy
    exact he.not_ge hxy
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp cd.isOpen_compl _ h0
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ lt_of_not_ge (fun hxy' ↦ ?_)⟩
  have : dist x.1 y.1 ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, abs_of_nonneg dist_nonneg] using hxy
  exact sub this ⟨(x, y), ⟨⟨hx, hy⟩, hxy'⟩, rfl⟩

variable {a b : ℝ} {good : Set ℝ} {α : Type*} {u : ℝ → α}

/-- Select good points by a step function, prioritizing an arbitrary set `T`
where available. -/
lemma sample (hu : StepOn u (Ioc a b))
    (hg : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ good)
    (T : Set ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, StepOn σ (Ioc a b) ∧
      ∀ x ∈ Ioc a b, σ x ∈ Ioc a b ∩ good ∧ dist x (σ x) < δ ∧ u (σ x) = u x ∧
        (x ∈ T ∩ good → σ x ∈ T) := by
  by_cases hab : a < b
  swap
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hab)]
    exact ⟨id, .empty, fun _ hx ↦ hx.elim⟩
  let R x y := y ∈ Ioc a b ∩ good ∧ dist x y < δ ∧ u y = u x ∧ (x ∈ T ∩ good → y ∈ T)
  let P l r := ∃ σ : ℝ → ℝ, StepOn σ (Ioc l r) ∧ ∀ x ∈ Ioc l r, R x (σ x)
  refine hu.chain_small hab (P := P) hδ ?_ ?_
  · intro l r hl hlr hr hrl hconst
    have sub : Ioc l r ⊆ Ioc a b := Ioc_subset_Ioc hl hr
    obtain ⟨y, hy, hgy, hTy⟩ : ∃ y ∈ Ioc l r, y ∈ good ∧
        ((Ioc l r ∩ (T ∩ good)).Nonempty → y ∈ T) := by
      by_cases hn : (Ioc l r ∩ (T ∩ good)).Nonempty
      · obtain ⟨y, hy, hyt, hyg⟩ := hn
        exact ⟨y, hy, hyg, fun _ ↦ hyt⟩
      · have hg' : ∀ᵐ x ∂volume.restrict (Ioc l r), x ∈ good :=
          ae_restrict_of_ae_restrict_of_subset sub hg
        have : NeZero (volume.restrict (Ioc l r)) := ⟨by simp [hlr]⟩
        obtain ⟨y, hy, hyg⟩ := ((ae_restrict_mem measurableSet_Ioc).and hg').exists
        exact ⟨y, hy, hyg, fun e ↦ (hn e).elim⟩
    refine ⟨fun _ ↦ y, .const _, fun x hx ↦ ⟨⟨sub hy, hgy⟩, ?_,
      (hconst _ hy).trans (hconst _ hx).symm, fun hxt ↦ hTy ⟨x, hx, hxt⟩⟩⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
  · rintro l m r _ _ _ _ ⟨σ, hs, hs'⟩ ⟨τ, ht, ht'⟩
    refine ⟨_, hs.glue ht, fun x hx ↦ ?_⟩
    by_cases h : x ≤ m
    · rw [ite_eq_left h]
      exact hs' x ⟨hx.1, h⟩
    · rw [ite_eq_right h]
      exact ht' x ⟨lt_of_not_ge h, hx.2⟩

variable [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

lemma sample_ae (hu : StepOn u (Ioc a b))
    (hg : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ good)
    (hf : Measurable f) :
    ∃ σ : ℕ → ℝ → ℝ, (∀ n, StepOn (σ n) (Ioc a b)) ∧
      (∀ n x, x ∈ Ioc a b → σ n x ∈ Ioc a b ∩ good ∧
        dist x (σ n x) < (1 / 2) ^ n ∧ u (σ n x) = u x) ∧
      ∀ᵐ x ∂volume.restrict (Ioc a b),
        Tendsto (fun n ↦ f (σ n x)) atTop (𝓝 (f x)) := by
  -- Inner regularity on the graph gives a sequence of compacta, missing
  -- less than 2^(-n) of the graph measure.
  let μ := volume.restrict (Ioc a b)
  let F (x : ℝ) := (x, f x)
  let G := {p : ℝ × E | p.2 = f p.1}
  let ν := μ.map F
  have mF : Measurable F := measurable_id.prodMk hf
  have mG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  choose K hK cK hν using fun n : ℕ ↦ mG.exists_isCompact_sdiff_lt
    (measure_ne_top ν _) (show (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 from pow_ne_zero _ (by simp))
  have hae : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, F x ∈ K n := by
    have hsum : (∑' n, μ (F ⁻¹' (G \ K n))) ≠ ⊤ := by
      have : (∑' n, μ (F ⁻¹' (G \ K n))) ≤ 2 := by
        conv_rhs => rw [← ENNReal.tsum_geometric_two]
        refine ENNReal.tsum_le_tsum (fun n ↦ ?_)
        rw [← Measure.map_apply mF (mG.diff (cK n).measurableSet)]
        exact (hν n).le
      exact (lt_of_le_of_lt this (by norm_num)).ne
    filter_upwards [ae_eventually_notMem hsum] with x hx
    filter_upwards [hx] with n hn using of_not_not (fun h ↦ hn ⟨rfl, h⟩)
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ n
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  choose δ hδ hd using fun n ↦ modulus (cK n) (hK n) (he n)
  choose σ hs hs' using fun n ↦ hu.sample hg (F ⁻¹' K n)
    (min (ε n) (δ n)) (lt_min (he n) (hδ n))
  refine ⟨σ, hs, ?_, ?_⟩
  · intro n x hx
    obtain ⟨h₁, h₂, h₃, -⟩ := hs' n x hx
    exact ⟨h₁, (lt_min_iff.mp h₂).1, h₃⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, hg, hae] with x hx hxg hxK
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    have he' : Tendsto ε atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hxK, he'.eventually (gt_mem_nhds hη)] with n hn heη
    obtain ⟨-, h₂, -, h₄⟩ := hs' n x hx
    rw [dist_comm]
    exact lt_trans (hd n _ hn _ (h₄ ⟨hn, hxg⟩) (lt_min_iff.mp h₂).2) heη

end StepOn

end OAI.NumberTheory.Langlands
