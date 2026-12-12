module
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps

/-!
# Failure rows
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter MeasureTheory Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Failure
open scoped Classical BigOperators

theorem bump {S : Set Circle} {b : ℝ} (hs : IsClosed S) (hb : circleMeasure.real S < b) :
    ∃ f : C(Circle, ℝ), (∀ z, (if z ∈ S then (1:ℝ) else 0) ≤ f z) ∧
      (∫ z, f z ∂circleMeasure) ≤ b := by
  have bp : 0 < b := lt_of_le_of_lt measureReal_nonneg hb
  obtain ⟨U, hU, hu, hb'⟩ := S.exists_isOpen_lt_of_lt (μ := circleMeasure)
    (ENNReal.ofReal b) (by
      rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal bp.le])
  obtain ⟨f,h0,h1,hf⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hs
    (disjoint_compl_left.mono_right hU)
  refine ⟨f, fun z => ?_, ?_⟩
  · split
    · exact (h1 ‹_›).ge
    · exact (hf _).1
  calc
    _ ≤ ∫ z, U.indicator (fun _ => (1:ℝ)) z ∂circleMeasure := by
      apply integral_mono (loop_integrable f.continuous)
        ((integrable_const _).indicator hu.measurableSet)
      intro z
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]; exact (hf z).2
      · rw [indicator_of_notMem hz]; exact (h0 hz).le
    _ ≤ b := by
      rw [integral_indicator hu.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      apply le_of_lt
      rwa [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal bp.le] at hb'

variable {M : ThermalReg w}

def frac (bad : ∀ i, Finset (M i)) (i : ι) : ℝ :=
  (bad i).card / M.dim i

def limit (bad : ∀ i, Finset (M i)) : ℝ :=
  limUnder w.U (frac bad)

theorem tendsto (bad : ∀ i, Finset (M i)) :
    Tendsto (frac bad) w.U (𝓝 (limit bad)) := by
  obtain ⟨x,-,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).ultrafilter_le_nhds
    (w.U.map (frac bad)) (by
      rw [le_principal_iff]
      change ∀ᶠ i in w.U, frac bad i ∈ Icc 0 1
      refine .of_forall fun i => ?_
      unfold frac
      have hd := M.dim_pos i
      exact ⟨by positivity, (div_le_one hd).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))⟩)
  have ht : Tendsto (frac bad) w.U (𝓝 x) := h
  rwa [limit, ht.limUnder_eq]

theorem nonneg (bad : ∀ i, Finset (M i)) : 0 ≤ limit bad :=
  ge_of_tendsto (tendsto bad) (.of_forall fun i => by
    unfold frac
    have hd := M.dim_pos i
    positivity)

theorem frac_expect (bad : ∀ i, Finset (M i)) (i) :
    (𝔼 k, if k ∈ bad i then (1:ℝ) else 0) = frac bad i := by
  simp [frac, Finset.expect, NNRat.smul_def, Frame.dim, div_eq_inv_mul]

variable {J : Type} [Finite J]

def badRows (p : ∀ i, M i → J) (S : J → Set Circle) (z : Circle) (i : ι) : Finset (M i) :=
  Finset.univ.filter fun k => z ∈ S (p i k)

omit [Finite J] in
theorem mem_badRows (p : ∀ i, M i → J) (S : J → Set Circle)
    (z : Circle) (i : ι) (k : M i) :
    k ∈ badRows p S z i ↔ z ∈ S (p i k) := by simp [badRows]

private theorem cheap_convex (b : ℝ) :
    Convex ℝ {f : C(Circle, ℝ) | (∫ z, f z ∂circleMeasure) ≤ b} := by
  intro f hf g hg s t hs ht hst
  simp only [mem_ofPred_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply] at *
  rw [integral_add, integral_smul, integral_smul]
    <;> try exact loop_integrable (by fun_prop)
  exact (add_le_add (smul_le_smul_of_nonneg_left hf hs)
    (smul_le_smul_of_nonneg_left hg ht)).trans
      (by rw [← add_smul, hst, one_smul])

/-- One continuous majorant on the limiting bad-row fraction,
by taking an ultralimit of averages of bumps from a finite palette. -/
theorem majorant (p : ∀ i, M i → J) (S : J → Set Circle)
    (hS : ∀ j, IsClosed (S j))
    {b : ℝ} (hb : ∀ j, circleMeasure.real (S j) < b) :
    ∃ f : C(Circle, ℝ), (∀ z, limit (badRows p S z) ≤ f z) ∧
      (∫ z, f z ∂circleMeasure) ≤ b := by
  choose g hg hg' using fun j => bump (hS j) (hb j)
  let a (i) : C(Circle, ℝ) :=
    ∑ k, (M.dim i)⁻¹ • g (p i k)
  obtain ⟨f,hf,h⟩ := ((finite_range g).isCompact_convexHull ℝ).ultrafilter_le_nhds
    (w.U.map a) (by
      rw [le_principal_iff]
      change ∀ᶠ i in w.U, a i ∈ convexHull ℝ (range g)
      refine .of_forall fun i => ?_
      have hd := M.dim_pos i
      exact (convex_convexHull ..).sum_mem (fun _ _ => by positivity)
        (by simp [Frame.dim])
        (fun _ _ => subset_convexHull _ _ (mem_range_self _)))
  refine ⟨f,fun z => ?_, convexHull_min ?_ (cheap_convex _) hf⟩
  · have ht : Tendsto a w.U (𝓝 f) := h
    apply le_of_tendsto_of_tendsto' (tendsto (badRows p S z))
      ((continuous_eval_const z).tendsto _ |>.comp ht)
    intro i
    rw [← frac_expect]
    calc
      _ ≤ 𝔼 k, g (p i k) z := by
        apply Finset.expect_le_expect
        intro k _
        simp only [mem_badRows]
        exact hg (p i k) z
      _ = _ := by
        simp [a, Finset.expect, NNRat.smul_def, ContinuousMap.sum_apply, Frame.dim,
          Finset.mul_sum]
  · rintro _ ⟨j,rfl⟩
    exact hg' j

theorem integral_sqrt_le (f : C(Circle, ℝ)) (hf : ∀ z, 0 ≤ f z)
    {b : ℝ} (hb : 0 < b) (h : (∫ z, f z ∂circleMeasure) ≤ b) :
    (∫ z, Real.sqrt (f z) ∂circleMeasure) ≤ Real.sqrt b := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt b by positivity)
  calc
    _ = ∫ z, 2 * Real.sqrt b * Real.sqrt (f z) ∂circleMeasure :=
      (integral_const_mul ..).symm
    _ ≤ ∫ z, b + f z ∂circleMeasure := by
      apply integral_mono (loop_integrable (by fun_prop)) (loop_integrable (by fun_prop))
      intro z
      nlinarith only [sq_nonneg (Real.sqrt b - Real.sqrt (f z)),
        Real.sq_sqrt hb.le, Real.sq_sqrt (hf z)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (loop_integrable f.continuous), integral_const,
          probReal_univ, one_smul]
      nlinarith only [h, Real.sq_sqrt hb.le]

variable {X : ThermalReg w → Type*} [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {cold : ∀ A, X A} {V : ThermalReg w}

/-- Estimate the cost of replacing boundary data by exact successful returns,
with fallback to common source data on failure. -/
theorem dist_paint (P : RowMaps cold)
    (p : ∀ i, M i → J) (S : J → Set Circle) (z : Circle) (x y : J → X V)
    {B τ : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ τ)
    (good : ∀ j, z ∉ S j → dist (x j) (y j) ≤ τ)
    (bad : ∀ j, z ∈ S j → dist (x j) (y j) ≤ B) :
    dist (P.paint p x) (P.paint p y) ≤ τ + B * Real.sqrt (limit (badRows p S z)) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ τ^2 + B^2 * limit (badRows p S z) := by
      apply le_of_tendsto_of_tendsto' (P.dist_paint_sq p x y)
        (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto (badRows p S z))))
      intro i
      rw [← frac_expect]
      calc
        _ ≤ 𝔼 k, (τ^2 +
            B^2 * (if k ∈ badRows p S z i then 1 else 0)) := by
          apply Finset.expect_le_expect
          intro k _
          simp only [mem_badRows]
          split
          · rw [mul_one]
            exact (pow_le_pow_left₀ dist_nonneg (bad _ ‹_›) _).trans (le_add_of_nonneg_left
              (sq_nonneg _))
          · rw [mul_zero,add_zero]
            exact pow_le_pow_left₀ dist_nonneg (good _ ‹_›) _
        _ = _ := by simp [Finset.expect_add_distrib, Finset.mul_expect]
    _ ≤ _ := by
      rw [add_sq, mul_pow, Real.sq_sqrt (nonneg _)]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
