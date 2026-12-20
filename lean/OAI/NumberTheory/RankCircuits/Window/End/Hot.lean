module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Profile
public import OAI.NumberTheory.RankCircuits.Window.Lap.Short

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Palette

/-- The Gaussian palette used on large layouts. -/
def hot {X : ℝ} (hx : 0 < X) : Palette where
  n := 1
  np := zero_lt_one
  c := radius X
  meas := by fun_prop
  cap := 4*X^4
  mem := fun x => ⟨lt_of_lt_of_le (by positivity) (radius_mem hx.le x).1,
    (radius_mem hx.le x).2⟩
  base := gauss
  prob := inferInstance

-- One-sided tilted averaging.
private lemma tilted_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f w : Ω → ℝ} {c B : ℝ} (hi : Integrable f μ)
    (hw : Integrable w μ) (hw' : ∫ a, w a ∂μ = 1)
    (h : ∀ a, |f a - w a * c| ≤ w a * B) :
    |(∫ a, f a ∂μ) - c| ≤ B := by
  have he : ∫ a, w a * c ∂μ = c := by rw [integral_mul_const, hw', one_mul]
  rw [← he, ← integral_sub hi (hw.mul_const _)]
  exact abs_int_bound _ (hw.mul_const B) h (by rw [integral_mul_const, hw', one_mul])

variable (P : Palette)

lemma f_int : Integrable (fun a => P.f a.1) P.law :=
  measurePreserving_fst.integrable_comp_of_integrable P.intable_f

lemma tilt_two {F : Style → Style → ℝ} {c B M : ℝ}
    (hm : Measurable (Function.uncurry F)) (hM : ∀ a b, |F a b| ≤ M)
    (h : ∀ a u, |(∫ v, F a (u,v) ∂P.base) - c| ≤ B) :
    |(∫ p, P.ff p * F p.1 p.2 ∂P.two) - c| ≤ B := by
  have hi := P.intable_weighted (F := fun p => F p.1 p.2) hm (fun _ => hM ..)
  rw [integral_prod _ hi]
  apply tilted_bound hi.integral_prod_left P.f_int P.law_f
  intro a
  simp only [ff, mul_assoc, integral_const_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (P.f_pos _)]
  apply mul_le_mul_of_nonneg_left _ (P.f_pos _).le
  have hm' : Measurable (F a) := hm.fun_comp (f := fun b => (a,b)) (by fun_prop)
  have hi' : Integrable (fun b => P.f b.1 * F a b) (P.unif.prod P.base) :=
    intable_of_bound _ (P.f_int.mul_const M)
      (Measurable.aestronglyMeasurable ((P.meas_f.fun_comp measurable_fst).mul hm'))
      (fun b => by
        rw [abs_mul, abs_of_pos (P.f_pos _)]
        exact mul_le_mul_of_nonneg_left (hM _ _) (P.f_pos _).le)
  rw [law, integral_prod _ hi']
  apply tilted_bound hi'.integral_prod_left P.intable_f P.int_f
  intro u
  dsimp only
  rw [integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (P.f_pos _)]
  exact mul_le_mul_of_nonneg_left (h _ _) (P.f_pos _).le

lemma hot_mean (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) {X : ℝ} (hx : 0 < X) :
    HeatAvg S θ X ((hot hx).mixedAvg S θ 1) := by
  refine ⟨cont_mixedAvg .., fun d c B h => ?_⟩
  rw [mixedAvg_int]
  simp_rw [div_one]
  let Q := hot hx
  apply Q.tilt_two (F := fun a b => mixed S θ d (Q.C a) (Q.C b))
    (by unfold Function.uncurry; fun_prop) (fun _ _ => mixed_bound ..)
  intro a u
  exact h (Q.C a)
    (((radius_mem hx.le _).1).trans (le_mul_of_one_le_left (Q.mem _).1.le (Q.z_lower _)))
    (Q.z u) (Q.z_lower _)

end Palette

end OAI.NumberTheory.RankCircuits.Window
