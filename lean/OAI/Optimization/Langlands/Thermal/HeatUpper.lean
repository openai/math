module

public import OAI.Optimization.Langlands.Thermal.Heat
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Testing heat against the exponential action

If all endpoints lie below Y, then heat ≤ fused heat ≤ action.
Test the lower envelope at the upper event comparing two exponentials
in the pair law.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {X Y : Score L}

namespace Legs

variable (F : Legs C L)

theorem out_le (hY : Y.Bounded) (h : ∀ i, F.X (some i) ≤ Y)
    {x y} (e : x ≤ y) :
    F.out y - F.out x ≤ mass C.θ⁻¹ Y y - mass C.θ⁻¹ Y x := by
  rw [out, out, ← Finset.expect_sub_distrib]
  exact av_le fun i => mass_inc_pos (inv_nonneg.mpr C.θpos.le) (F.bounded (some i)) hY (h i) e

omit [CutOK L] in
@[simp] theorem out_fuse (hY : Y.Bounded) (x) :
    (F.fuse hY).out x = mass C.θ⁻¹ Y x :=
  Fintype.expect_const (ι := C.Index) (mass C.θ⁻¹ Y x)

theorem heat_le_fuse (hY : Y.Bounded) (h : ∀ i, F.X (some i) ≤ Y) :
    F.heat ≤ (F.fuse hY).heat := by
  refine integral_mono F.integrable_low (integrable_low _) (fun z => le_ciInf fun x => ?_)
  refine (F.low_le z x).trans ?_
  simp only [price, out_fuse]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (F.out_le hY h le_top) (Real.exp_pos _).le)

end Legs

theorem integrable_pair_grid (hX : X.Bounded) (hY : Y.Bounded) {f : (ℝ × ℝ) → ℝ}
    (hf : Continuous f) :
    Integrable f (X.pairGrid Y).law := by
  obtain ⟨a, b, hX⟩ := hX
  obtain ⟨c, d, hY⟩ := hY
  rw [← Score.ae_mem_iff, (X.realizes_fst Y).law] at hX
  rw [← Score.ae_mem_iff, (X.realizes_snd Y).law] at hY
  exact integrable_compact (isCompact_Icc.prod isCompact_Icc)
    ((ae_of_ae_map measurable_fst.aemeasurable hX).and
      (ae_of_ae_map measurable_snd.aemeasurable hY)) hf

namespace Legs
variable (F : Legs C L)

theorem low_fuse_le (hY : Y.Bounded) (t : ℝ) :
    (F.fuse hY).low t ≤
      ∫ p : ℝ × ℝ, C.cross p.1 p.2 t ∂((F.X none).pairGrid Y).law := by
  let D := (F.X none).pairGrid Y
  let a := Real.exp (t / C.r)
  let b := Real.exp (-t / C.θ)
  let f (p : ℝ × ℝ) := Real.exp (-p.1 / C.r)
  let g (p : ℝ × ℝ) := Real.exp (p.2 / C.θ)
  let S := {p | a * f p ≤ b * g p}
  have aa : 0 ≤ a := (Real.exp_pos _).le
  have bb : 0 ≤ b := (Real.exp_pos _).le
  have hS : UpperEvent S := by
    refine ⟨measurableSet_le (by unfold f; fun_prop) (by unfold g; fun_prop), ?_⟩
    intro p q h e
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg h.1) C.rpos.le)) aa).trans
        (e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right h.2 C.θpos.le)) bb))
  have i : Integrable f D.law := integrable_pair_grid (F.bounded _) hY (by unfold f; fun_prop)
  have j : Integrable g D.law := integrable_pair_grid (F.bounded _) hY (by unfold g; fun_prop)
  have eq : (fun p : ℝ × ℝ => C.cross p.1 p.2 t) =
      S.piecewise (fun p => a * f p) (fun p => b * g p) := by
    ext p
    by_cases h : p ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact min_eq_left h
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      exact min_eq_right (le_of_not_ge h)
  have r (s) (hs : UpperEvent s) :
      (F.fuse hY).out (D.cut s) = ∫ p in s, g p ∂D.law := by
    rw [out_fuse, grid_mass ((F.X none).realizes_snd Y) hs (inv_ne_zero C.θpos.ne')]
    simp only [g, D, div_eq_inv_mul]
  refine ((F.fuse hY).low_le t (D.cut S)).trans_eq ?_
  have l : (F.fuse hY).μ none (D.cut S) = ∫ p in S, f p ∂D.law := by
    change mass (-C.r⁻¹) (F.X none) _ = _
    rw [grid_mass ((F.X none).realizes_fst Y) hS (neg_ne_zero.mpr (inv_ne_zero C.rpos.ne'))]
    simp only [f, D, div_eq_inv_mul, mul_neg, neg_mul]
  have rr : (F.fuse hY).out ⊤ = ∫ p, g p ∂D.law := by
    simpa using r _ UpperEvent.univ
  rw [price, l, rr, r _ hS, eq, integral_piecewise hS.meas
    (i.const_mul a).integrableOn (j.const_mul b).integrableOn,
    integral_const_mul, integral_const_mul, ← integral_add_compl hS.meas j, add_sub_cancel_left]

theorem fuse_heat_le_action (hY : Y.Bounded) :
    (F.fuse hY).heat ≤ action (F.X none) Y := by
  let f (t) (p : ℝ × ℝ) := C.cross p.1 p.2 t
  let D := (F.X none).pairGrid Y
  have i : Integrable (Function.uncurry f) (volume.prod D.law) := by
    rw [integrable_prod_iff']
    · refine ⟨.of_forall fun p => (C.cross_integrates p.1 p.2).1, ?_⟩
      have eq (p : ℝ × ℝ) :
          ∫ t, ‖Function.uncurry f (t, p)‖ = Real.exp (p.2 - p.1) := by
        refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) (C.cross_integrates p.1 p.2).2
        change ‖C.cross p.1 p.2 t‖ = _
        exact Real.norm_of_nonneg (by unfold Climate.cross; positivity)
      simp_rw [eq]
      exact integrable_pair_grid (F.bounded _) hY (by fun_prop)
    · unfold Function.uncurry f Climate.cross
      fun_prop
  refine (integral_mono (integrable_low _) i.integral_prod_left (F.low_fuse_le hY)).trans_eq ?_
  change (∫ t, ∫ p, f t p ∂D.law) = _
  rw [integral_integral_swap i]
  simp only [f, (C.cross_integrates _ _).2, D, Score.law_pairGrid, action]

end Legs

end OAI.Optimization.Langlands.Thermal
