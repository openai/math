module

public import OAI.NumberTheory.RankCircuits.Window.Rail.Gaussian
public import OAI.NumberTheory.RankCircuits.Window.Echo.Angle
public import OAI.NumberTheory.RankCircuits.Window.Cell.Mean

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


private lemma quarter_avg {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ]
    {f : α → α} (h : MeasurePreserving f μ ν)
    {F : α → ℝ} (hm : Measurable F) {c B : ℝ} (hb : ∀ x, |F x| ≤ B)
    (hc : ∀ x, F x + F (f x) = 2*c) :
    ((∫ x, F x ∂μ) + ∫ x, F x ∂ν) / 2 = μ.real Set.univ * c := by
  rw [← int_map h F hm.aestronglyMeasurable, ← integral_add
    (intable_c hm.aestronglyMeasurable _ hb)
    (intable_c (hm.fun_comp h.measurable).aestronglyMeasurable _ (fun _ => hb _))]
  simp_rw [hc, integral_const, smul_eq_mul]
  ring

open Set

lemma Rail.avg {p : Nat.Primes} {d θ : ℝ} (R : Rail d θ)
    (ht : TraceAngle p θ) {F : ℝ × ℝ → ℝ} (hm : Measurable F)
    {B c : ℝ} (hb : ∀ v, |F v| ≤ B)
    (hc : ∀ u v, F (u,v) + F (v,-u) = 2*c)
    {φ : ℝ} (hφ : φ = θ ∨ φ = 2*θ) (a b : ℝ) :
    ShiftMean
      (fun t => ∫ z, F (pairAt φ z.2) ∂R.strip (Ioc (t+a) (t+b)))
      (max (b-a) 0 * ∫ v, F v ∂pair φ) := by
  rw [← int_map (pair_mp φ) F hm.aestronglyMeasurable]
  have vol (t : ℝ) : (volume.restrict (Ioc (t+a) (t+b))).real univ = max (b-a) 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
      volume_real_Ioc, add_sub_add_left_eq_sub]
  by_cases h : θ ≠ π/2
  · apply ShiftMean.of_eq
    intro t
    rw [R.strip_gaussian (ht.irrational h) measurableSet_Ioc measure_Ioc_lt_top.ne,
      integral_fun_snd (fun v => F (pairAt φ v)), vol, smul_eq_mul]
  push Not at h
  subst θ
  rcases hφ with rfl|rfl
  · have eq (v) : pairAt (π/2) v = v := by simp [pairAt]
    simp_rw [eq]
    have mp : MeasurePreserving (fun v => (v.2,-v.1)) (gauss.prod gauss) (gauss.prod gauss) := by
      have swap : MeasurePreserving Prod.swap (gauss.prod gauss) (gauss.prod gauss) :=
        ⟨by fun_prop, Measure.prod_swap⟩
      exact ((MeasurePreserving.id gauss).prod gauss_neg).comp swap
    have val := quarter_avg mp hm hb (c := c) (fun v => hc v.1 v.2)
    rw [add_self_div_two, probReal_univ, one_mul] at val
    rw [val]
    apply ShiftMean.of_step d
    intro t
    have mps := R.strip_step_Ioc 1 (t+a) (t+b)
    simp only [Nat.cast_one, one_mul, add_right_comm t _ d] at mps
    rw [quarter_avg mps (hm.fun_comp measurable_snd) (c := c)
        (fun z => hb z.2) (fun z => by simpa [railShift, rot] using hc z.2.1 z.2.2)]
    rw [measureReal_def, R.strip_univ measurableSet_Ioc, ← measureReal_def, volume_real_Ioc,
      add_sub_add_left_eq_sub]
  · have eq (v) : pairAt (2*(π/2)) v = (v.1,-v.1) := by
      rw [show 2*(π/2) = π by ring]
      simp [pairAt]
    simp_rw [eq]
    apply ShiftMean.of_eq
    intro t
    have hh := int_map (R.strip_marginal (s := Ioc (t+a) (t+b)) measurableSet_Ioc)
      (fun v => F (v.2,-v.2)) (by exact (hm.fun_comp (by fun_prop)).aestronglyMeasurable)
    rw [integral_fun_snd (fun x => F (x,-x)), vol, smul_eq_mul] at hh
    rw [integral_fun_fst (fun x => F (x,-x)), probReal_univ, one_smul]
    exact hh

end OAI.NumberTheory.RankCircuits.Window
