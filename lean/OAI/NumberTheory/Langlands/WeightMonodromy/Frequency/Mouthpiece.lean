module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
import OAI.NumberTheory.Langlands.TranslatesBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Recurrence: normalizing the data
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Filter Real

lemma norm_tends : Tendsto (fun v : FinPlace ℚ => (v.q : ℝ)) cofinite atTop :=
  tendsto_atTop.mpr fun b => ((PNT.ideals ℚ).finite_le b).subset
    fun v hv => le_of_not_ge (show ¬b ≤ (v.q : ℝ) from hv)

lemma Sharp.rescale {a a' : FinPlace ℚ → ℂ} {m : ℂ} {β : ℝ}
    (ha : Sharp a β) (hm : m ≠ 0) (he : ∀ᶠ v in cofinite, a' v = m * a v) :
    Sharp a' β := by
  have hp : 0 < ‖m‖ ^ 2 := by positivity
  constructor
  · intro b hb
    obtain ⟨u, hu, hub⟩ := exists_between hb
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hub)).comp norm_tends
    filter_upwards [he, ha.upper u hu, ht.eventually (eventually_ge_atTop (‖m‖ ^ 2))]
      with v hv hlow hhigh
    have : 0 < (v.q : ℝ) := (PNT.ideals ℚ).pos v
    rw [hv, norm_mul, mul_pow, ← sub_add_cancel b u, Real.rpow_add this]
    exact mul_le_mul hhigh hlow (sq_nonneg _) (hp.le.trans hhigh)
  · let S := PNT.ideals ℚ
    obtain ⟨w, hw⟩ := ((show {v | ¬a' v = m * a v}.Finite from he).image S.L).bddAbove
    intro b hb
    obtain ⟨u, hu, hub⟩ := exists_between hb
    have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hu))
    refine ((ha.lower u hub).and_eventually ((eventually_gt_atTop w).and
      (ht.eventually (eventually_ge_atTop (‖m‖ ^ 2)⁻¹)))).mono ?_
    rintro T ⟨hmass, hwT, ht⟩
    calc
      _ ≤ ‖m‖ ^ 2 * exp (u * T) := by
        change _ ≤ exp ((u - b) * T) at ht
        rw [sub_mul, exp_sub, ← one_div, div_le_div_iff₀ hp (exp_pos _), one_mul] at ht
        rwa [mul_comm (‖m‖ ^ 2)]
      _ < _ := by
        refine (mul_lt_mul_of_pos_left hmass hp).trans_eq ?_
        unfold PNT.Size.mass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have he : a' v = m * a v := by
          by_contra hn
          exact not_lt_of_ge (hw ⟨v,hn,rfl⟩) (hwT.trans_le ((S.mem_window bddAbove_Icc).mp hv).1)
        dsimp only
        rw [smul_eq_mul, he, norm_mul, mul_pow, smul_eq_mul, mul_left_comm]

variable {k G : Type} [Field k] [Group G] {c : G → k} {r : ℕ} {A B : G → Fin r → k}

lemma kernel_finite (h : ∀ g x, c (x * g⁻¹) = ∑ i, A x i * B g i) :
    FiniteTranslates c := by
  let V := Submodule.span k (Set.range fun i x => A x i)
  have hsub : translateSpan c ≤ V := by
    refine translateSpan_le.mpr fun g => ?_
    rw [show rightTranslate g c = ∑ i, B g⁻¹ i • (fun x => A x i) from funext fun x => by
      simpa [rightTranslate_apply, Finset.sum_apply, mul_comm] using h g⁻¹ x]
    exact Submodule.sum_mem _ fun i _ => V.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have : FiniteDimensional k V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  exact FiniteDimensional.of_injective _ (Submodule.inclusion_injective hsub)

/-- Annihilation property at w for a scalar sequence. -/
@[expose] def Kills (Q : Polynomial ℤ) (c : G → k) (w : G) : Prop :=
  ∀ x y, ∑ n ∈ Q.support, Q.coeff n * c (x * w ^ n * y) = 0

lemma kernel_kills
    (h : ∀ g x, c (x * g⁻¹) = ∑ i, A x i * B g i)
    (hc : ∀ g x, c (g * x) = c (x * g)) {w : G} {Q : Polynomial ℤ}
    (hq : ∀ i x, ∑ n ∈ Q.support, Q.coeff n * A (w ^ n * x) i = 0) :
    Kills Q c w := by
  intro x y
  have e (z : G) : c (x * z * y) = ∑ i, A (z*y) i * B x⁻¹ i := by
    rw [← h, inv_inv, mul_assoc, hc]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hq, zero_mul, Finset.sum_const_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
