module

public import Mathlib.Analysis.Fourier.AddCircleMulti

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

open UnitAddTorus

variable {d : Type*} [Fintype d]

local notation "G" => UnitAddTorus d

private lemma mFourier_apply_add (n : d → ℤ) (x y : G) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

private lemma coboundary {p : C(G, ℂ)} (hp : p ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ F : Finset (d → ℤ), ∀ x y : G,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ g : C(G, ℂ), ∀ z, p (z+y) - p z = g (z+x) - g z := by
  classical
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n, rfl⟩ := h
    refine ⟨{n}, fun x y h => ?_⟩
    by_cases hx : mFourier n x = 1
    · exact ⟨0, by simp [mFourier_apply_add, h n (by simp) hx]⟩
    refine ⟨((mFourier n y - 1) / (mFourier n x - 1)) • mFourier n, fun z => ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mFourier_apply_add]
    field_simp [sub_ne_zero.mpr hx]
  | zero => exact ⟨∅, fun _ _ _ => ⟨0, by simp⟩⟩
  | add p q _ _ ih jh =>
    obtain ⟨F, hF⟩ := ih
    obtain ⟨H, hH⟩ := jh
    refine ⟨F ∪ H, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y (fun n hn => h n (Finset.mem_union_left _ hn))
    obtain ⟨g, hg⟩ := hH x y (fun n hn => h n (Finset.mem_union_right _ hn))
    refine ⟨f+g, fun z => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination hf z + hg z
  | smul a p _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F, fun x y h => ?_⟩
    obtain ⟨f, hf⟩ := hF x y h
    exact ⟨a • f, fun z => by simp only [ContinuousMap.smul_apply, ← smul_sub, hf]⟩

private lemma some_step (f : C(G, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : G,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, (f (k • x + y)).re < (f (k • x)).re + ε := by
  have : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.mp this (ε/3) (by positivity)
  have herr (z : G) : |(f z).re - (p z).re| < ε/3 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt
      (by rw [← dist_eq_norm]
          exact (ContinuousMap.dist_apply_le_dist z).trans_lt hp')
  obtain ⟨F, hF⟩ := coboundary hp
  refine ⟨F, fun x y h => ?_⟩
  obtain ⟨g, hg⟩ := hF x y h
  let r (k : ℤ) := (g (k • x)).re
  have hr : BddAbove (Set.range r) :=
    ⟨‖g‖, Set.forall_mem_range.mpr fun k =>
      (Complex.re_le_norm _).trans (g.norm_coe_le_norm _)⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r)
    (sub_lt_self _ (show 0 < ε/3 by positivity))
  refine ⟨k, ?_⟩
  have hk' := le_csSup hr (Set.mem_range_self (k+1))
  simp only [r, add_smul, one_smul] at hk hk'
  have hstep := congrArg Complex.re (hg (k • x))
  simp only [Complex.sub_re] at hstep
  linarith only [hk, hk', hstep, abs_lt.mp (herr (k • x)), abs_lt.mp (herr (k • x + y))]

/-- Quantitative Kronecker: finite frequency conditions ensuring approximate generation. -/
lemma approx_gen {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (d → ℤ), ∀ x y : G,
      (∀ n ∈ F, mFourier n x = 1 → mFourier n y = 1) →
      ∃ k : ℤ, dist (k • x) y < ε := by
  classical
  obtain ⟨s, -, hs, hcov⟩ := (isCompact_univ (X := G)).finite_cover_balls
    (show 0 < ε/3 by positivity)
  let f (t : Finset G) : C(G, ℂ) :=
    ⟨fun z => Metric.infDist z ↑t,
     Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  choose F hF using fun t => some_step (f t) (show 0 < ε/3 by positivity)
  refine ⟨hs.toFinset.powerset.biUnion F, fun x y h => ?_⟩
  let t := hs.toFinset.filter fun z => ∃ k : ℤ, dist (k • x) z < ε/3
  have ht := Finset.mem_powerset.mpr (show t ⊆ hs.toFinset from Finset.filter_subset _ _)
  obtain ⟨k, hk⟩ := hF t x y (fun n hn => h n (Finset.mem_biUnion.mpr ⟨t, ht, hn⟩))
  change Metric.infDist (k • x + y) ↑t < Metric.infDist (k • x) ↑t + ε/3 at hk
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (k • x)))
  have hz'' : z ∈ (t : Set G) :=
    Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hz, k, hz'⟩
  have : Metric.infDist (k • x + y) ↑t < ε/3 + ε/3 :=
    hk.trans (add_lt_add_left ((Metric.infDist_le_dist_of_mem hz'').trans_lt hz') _)
  obtain ⟨w, hw, hw'⟩ := (Metric.infDist_lt_iff ⟨z, hz''⟩).mp this
  obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨l-k, ?_⟩
  rw [← dist_add_left (k • x), sub_smul, add_sub_cancel]
  linarith only [hl, hw', dist_triangle_right (l • x) (k • x + y) w]

end Echo

end OAI.NumberTheory.RankCircuits.Window
