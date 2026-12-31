module

public import OAI.Optimization.Langlands.Thermal.Dye
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Expanding mass
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

def second (x : ℝ) := 1/2 + (Real.exp x - (1 + x + x^2/2)) / x^2

theorem exp_eq (x : ℝ) : Real.exp x = 1 + x + x^2 * second x := by
  obtain rfl|h := eq_or_ne x 0
  · simp
  unfold second
  field_simp
  ring

@[simp] theorem second_zero : second 0 = 1/2 := by simp [second]

@[fun_prop] theorem continuous_second : Continuous second := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain rfl|h := eq_or_ne x 0
  · have k := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
    norm_num [Finset.sum_range_succ, Nat.factorial] at k
    rw [ContinuousAt, second_zero]
    unfold second
    simpa only [add_zero] using k.const_add (1/2:ℝ)
  · unfold second
    fun_prop (disch := positivity)

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {X : Score L} {a s : ℝ}

def mist (X : Score L) (x : L) (u : ℝ) : ℝ :=
  ∫ z, z^2 * second (u*z) ∂(X.cutLaw x)

theorem mist_top (X : Score L) :
    mist X ⊤ 0 = X.d2 0 ^ 2 * (1/2) := by
  rw [mist, Score.cutLaw_top, Score.d2_zero_sq, Score.pair_self_eq_integral]
  simp only [zero_mul, second_zero, integral_mul_const]

theorem continuous_mist (h : X.Bounded) (x) : Continuous (mist X x) := by
  obtain ⟨b, c, h⟩ := h
  have e : (X.cutLaw x).restrict (Set.Icc b c) = X.cutLaw x :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_mono (X.cutLaw_le x) (Score.ae_mem_iff.mpr h))
  unfold mist
  rw [← e]
  exact continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
    isCompact_Icc

theorem expand_mass (ha : a ≠ 0) (hs : 0 ≤ s) (h : X.Bounded) (x : L) :
    mass a (X.scale s) x =
      rk x + a*s * X.pair (Score.ind x) + (a*s)^2 * mist X x (a*s) := by
  have g := X.realizes_fst (Score.ind x)
  have y := X.realizes_snd (Score.ind x)
  have v := y.event_ge 1
  have k := grid_mass (g.scale hs) v ha
  have j := g.cutLaw v
  rw [y.cut_ge] at k j
  norm_num at k j
  have int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (X.cutLaw x) :=
    (integrable_law h hf).mono_measure (X.cutLaw_le _)
  calc
    _ = ∫ z, Real.exp (a*(s*z)) ∂(X.cutLaw x) := by
      rw [j, integral_map g.meas.aemeasurable (by fun_prop), k]
    _ = ∫ z, 1 + a*s*z + (a*s)^2 * (z^2 * second (a*s*z)) ∂(X.cutLaw x) :=
      integral_congr_ae (.of_forall fun z => by
        dsimp only; rw [exp_eq, ← mul_assoc]; ring)
    _ = _ := by
      rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
        integral_add (int continuous_const) (int (by fun_prop)), integral_const,
        integral_const_mul, integral_const_mul,
        Score.pair_ind, mist, Score.cutLaw_real_univ, smul_eq_mul, mul_one]

section

variable {ι : Type*} {u : Filter ι} {t z : ι → ℝ}

theorem lim_exp_sub (ht : Tendsto t u (𝓝 0)) (h : ∀ i, t i ≠ 0)
    {k : ℝ} (hz : Tendsto z u (𝓝 k)) :
    Tendsto (fun i => (Real.exp (t i * z i) - 1) / t i) u (𝓝 k) := by
  have m := continuous_second.tendsto _ |>.comp (ht.mul hz)
  have d := hz.add ((ht.mul (hz.pow 2)).mul m)
  rw [zero_mul (k ^ 2), zero_mul, add_zero] at d
  refine d.congr fun i => ?_
  dsimp
  rw [exp_eq, eq_div_iff (h i)]
  ring

theorem lim_mass_first (ha : a ≠ 0) (h : X.Bounded) (ht : Tendsto t u (𝓝 0)) (hp : ∀ i, 0 < t i)
    (x : L) :
    Tendsto (fun i => (mass a (X.scale (t i)) x - rk x) / (a * t i)) u
      (𝓝 (X.pair (Score.ind x))) := by
  have k := ht.const_mul a
  rw [mul_zero] at k
  have d := (k.mul ((continuous_mist h x).tendsto _ |>.comp k)).const_add
    (X.pair (Score.ind x))
  rw [zero_mul, add_zero] at d
  refine d.congr fun i => ?_
  dsimp
  rw [expand_mass ha (hp i).le h, eq_div_iff (mul_ne_zero ha (hp i).ne')]
  ring

end
end OAI.Optimization.Langlands.Thermal
