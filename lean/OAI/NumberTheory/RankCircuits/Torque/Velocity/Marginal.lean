module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Distance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open Filter MeasureTheory Topology

variable {μ ν : Measure ℝ}

private def cut (d x : ℝ) : ℝ :=
  (hinge x - hinge (x-d) - hinge (x-d) + hinge (x-2*d)) / (2*d^2)

private lemma cut_bound {d : ℝ} (p : 0 < d) (x : ℝ) : |cut d x| ≤ 1 := by
  unfold cut
  have s : 0 < 2*d^2 := by positivity
  rw [abs_div,abs_of_pos s, div_le_one s,abs_le]
  have m := hinge_taylor (x-d) d
  have n := hinge_taylor (x-d) (-d)
  rw [sub_add_cancel,abs_le] at m
  rw [show x-d + -d = x-2*d by ring,abs_le] at n
  exact ⟨by linear_combination m.1+n.1, by linear_combination m.2+n.2⟩

private def d (n : ℕ) : ℝ := 1 / (n+1)
private lemma dpos (n : ℕ) : 0 < d n := by unfold d; positivity

private lemma cut_lim (x a : ℝ) :
    Tendsto (fun n => cut (d n) (x + -a)) atTop
      (𝓝 ((Set.Ioi a).indicator (fun _ => 1) x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge a x with h|h
  · have t : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr h)))] with n hn
    have p := dpos n
    change d n < (x-a)/2 at hn
    have g : 0 ≤ x + -a := by linarith
    have j : 0 ≤ x + -a - d n := by linarith
    have k : 0 ≤ x + -a - 2*d n := by linarith
    unfold cut hinge
    rw [Set.indicator_of_mem (show x ∈ Set.Ioi a from h),
      max_eq_left g,max_eq_left j,max_eq_left k]
    field_simp
    ring
  · refine .of_forall (fun n => ?_)
    have p := dpos n
    have g : x + -a ≤ 0 := by linarith
    have j : x + -a - d n ≤ 0 := by linarith
    have k : x + -a - 2*d n ≤ 0 := by linarith
    unfold cut hinge
    dsimp only
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioi a from not_lt.mpr h),
      max_eq_right g,max_eq_right j,max_eq_right k]
    simp

/-- Squared positive-part transform of a (probability) measure. -/
def TailTest (μ : Measure ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, HasMean μ (fun x => hinge (x+c)) (q c)

private def diff (q : ℝ → ℝ) (c s : ℝ) :=
  (2*s^2)⁻¹ * (q c - q (c-s) - q (c-s) + q (c-2*s))

variable {q : ℝ → ℝ}

private lemma test_lim [IsProbabilityMeasure μ] (h : TailTest μ q) (a : ℝ) :
    Tendsto (fun n => diff q (-a) (d n)) atTop (𝓝 (μ.real (Set.Ioi a))) := by
  have m (c s : ℝ) : HasMean μ (fun x => cut s (x+c)) (diff q c s) := by
    have e := (h (c-s))
    simpa only [cut, diff, add_sub_assoc,div_eq_inv_mul] using
      ((((h c).sub e).sub e).add (h (c-2*s))).scale ((2*s^2)⁻¹)
  have t := tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (m (-a) (d n)).1.aestronglyMeasurable)
    (integrable_const _)
    (fun n => .of_forall (fun x => by rw [Real.norm_eq_abs]; exact cut_bound (dpos n) _))
    (.of_forall (fun x => cut_lim x a))
  rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one] at t
  exact t.congr (fun n => (m (-a) (d n)).val)

theorem TailTest.unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TailTest μ q) (k : TailTest ν q) : μ = ν := by
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  have r := tendsto_nhds_unique (test_lim h a) (test_lim k a)
  have e : μ (Set.Ioi a) = ν (Set.Ioi a) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp r
  rw [← Set.compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi,e]

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {φ : X → Y} {g : Y → ℝ} {a : ℝ}
lemma hasMean_map (p : Measurable φ) (k : Measurable g) :
    HasMean (m.map φ) g a ↔ HasMean m (fun x => g (φ x)) a := by
  have eqn := integral_map (μ := m) p.aemeasurable k.aestronglyMeasurable
  have i := integrable_map_measure (μ := m) k.aestronglyMeasurable p.aemeasurable
  exact ⟨fun h => ⟨i.mp h.1,eqn.symm.trans h.2⟩,fun h => ⟨i.mpr h.1,eqn.trans h.2⟩⟩
end

def tailCurve {P : Type*} [Lattice P] [Zero P] [Kit P] (x y : P) (c : ℝ) : ℝ :=
  D (shift x c ⊔ y) y

namespace Plane
variable {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)
    {f g : Label}

lemma tail_difference (h : PL f) (k : PL g) :
    TailTest (A.law.map (fun z => f z - g z))
      (tailCurve (A.render f) (A.render g)) := by
  intro c
  rw [hasMean_map (h.sub k).cont.measurable (by unfold hinge; fun_prop)]
  have m := A.mean_hinge (h.add (PL.const c)) k
  rw [A.render_shift h] at m
  simpa only [sub_add_eq_add_sub,tailCurve] using m

lemma tail_label (h : PL f) :
    TailTest (A.law.map f) (tailCurve (A.render f) 0) := by
  simpa using A.tail_difference h (PL.const 0)

theorem marginal [IsProbabilityMeasure μ] (h : PL f)
    (k : TailTest μ (tailCurve (A.render f) 0)) :
    A.law.map f = μ := by
  have : IsProbabilityMeasure (A.law.map f) :=
    (Measure.isProbabilityMeasure_map_iff h.cont.measurable.aemeasurable).2 inferInstance
  exact (A.tail_label h).unique k

end Plane
end OAI.NumberTheory.RankCircuits.Velo
