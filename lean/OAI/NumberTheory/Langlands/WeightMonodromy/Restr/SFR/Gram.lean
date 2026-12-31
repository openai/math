module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pages
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Threshold
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
Nested cuts to joint law from Gaussian marginals and second moments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open ProbabilityTheory MeasureTheory Filter Set

variable {n : ℕ}

def dot (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

variable {S : Type} [MeasurableSpace S] (P : Measure S)
  (A : (Fin n → ℝ) → ℝ → Set S)

structure Gram : Prop where
  anti (x) : Antitone (A x)
  meas (x t) : MeasurableSet (A x t)
  tail (x t) : P (A x t) = gaussianReal 0 (dot x x).toNNReal (Ici t)
  second (x y) : ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      (∫ z, z.1 * z.2 ∂μ) = dot x y ∧
      ∀ s t, P (A x s ∩ A y t) = μ (Ici s ×ˢ Ici t)

namespace Gram

variable [IsProbabilityMeasure P]

structure Scores where
  X (x : Fin n → ℝ) : S → ℝ
  meas (x) : Measurable (X x)
  law (x) : P.map (X x) = gaussianReal 0 (dot x x).toNNReal
  cut (x t) : A x t =ᵐ[P] X x ⁻¹' Ici t

variable {P A}

private theorem realize (h : Gram P A) : Nonempty (Scores P A) := by
  choose X m l c using fun x =>
    random_threshold P (A x) (h.anti x) (h.meas x) _ (h.tail x)
  exact ⟨⟨X,m,l,c⟩⟩

namespace Scores

variable (s : Scores P A)

private theorem second (h : Gram P A) (x y) :
    ∫ a, s.X x a * s.X y a ∂P = dot x y := by
  obtain ⟨μ, inst, hi, hu⟩ := h.second x y
  have m := (s.meas x).prodMk (s.meas y)
  have hl : P.map (fun a => (s.X x a, s.X y a)) = μ := by
    refine Score.measure_ext_Ici_prod fun t u => ?_
    rw [Measure.map_apply m (measurableSet_Ici.prod measurableSet_Ici), ← hu]
    exact measure_congr ((s.cut x t).inter (s.cut y u)).symm
  rw [← hl, integral_map m.aemeasurable (by fun_prop)] at hi
  exact hi

omit [IsProbabilityMeasure P] in
private theorem memLp (x) : MemLp (s.X x) 2 P := by
  refine (memLp_map_measure_iff (g := id) (by fun_prop) (s.meas x).aemeasurable).mp ?_
  rw [s.law]
  simpa using (memLp_id_gaussianReal 2)

private def error (x : Fin n → ℝ) (a : S) : ℝ :=
  s.X x a - ∑ i, s.X (Pi.single i 1) a * x i

omit [IsProbabilityMeasure P] in
private theorem expand (x) (f : S → ℝ) (hf : MemLp f 2 P) :
    ∫ a, s.error x a * f a ∂P =
    (∫ a, s.X x a * f a ∂P) -
      ∑ i, (∫ a, s.X (Pi.single i 1) a * f a ∂P) * x i := by
  have hi i : Integrable (fun a => s.X (Pi.single i 1) a * f a * x i) P :=
    ((s.memLp _).integrable_mul hf).mul_const _

  simp_rw [error, sub_mul, Finset.sum_mul, mul_right_comm _ (x _) (f _)]
  rw [integral_sub _ (integrable_finsetSum _ fun i _ => hi i),
      integral_finsetSum _ (fun i _ => hi i)]
  · simp_rw [integral_mul_const]
  · exact (s.memLp x).integrable_mul hf

private theorem error_zero (h : Gram P A) (x) :
    s.error x =ᵐ[P] 0 := by
  have orth y : ∫ a, s.X y a * s.error x a ∂P = 0 := by
    simp_rw [mul_comm (s.X y _)]
    rw [s.expand x _ (s.memLp y)]
    simp_rw [s.second h]
    simp [dot, Pi.single_apply, mul_comm (y _) (x _)]
  have m : MemLp (s.error x) 2 P :=
    (s.memLp x).sub (memLp_finsetSum _ fun i _ => (s.memLp _).mul_const _)
  have h0 : (fun a => s.error x a * s.error x a) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => mul_self_nonneg _)
      (m.integrable_mul m)).mp ?_
    rw [s.expand x _ m]
    simp [orth]
  exact h0.mono fun a ha => mul_self_eq_zero.mp ha

private def Z (a : S) (i : Fin n) : ℝ := -s.X (Pi.single i 1) a

omit [IsProbabilityMeasure P] in
private theorem Zmeas : Measurable s.Z :=
  measurable_pi_iff.mpr fun _ => (s.meas _).neg

private theorem proj (h : Gram P A) (x) :
    (fun a => dot (s.Z a) x) =ᵐ[P] (fun a => -s.X x a) := by
  filter_upwards [s.error_zero h x] with a ha
  rw [sub_eq_zero.mp (show s.error x a = 0 from ha)]
  simp [dot,Z]

private theorem normal_Z (h : Gram P A) : P.map s.Z = normal n := by
  unfold normal
  apply charFun_eq_pi_iff.mp
  intro t
  refine Eq.trans (b := charFun (P.map (s.X t.ofLp)) (-1)) ?_ ?_
  · have m : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → _) := by fun_prop
    rw [Measure.map_map m s.Zmeas, charFun_apply, charFun_apply,
      integral_map (m.comp s.Zmeas).aemeasurable (by fun_prop),
      integral_map (s.meas _).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [s.proj h t.ofLp] with a ha
    simp only [Function.comp_apply, PiLp.inner_apply, Real.inner_apply]
    rw [mul_neg_one, ← ha]; rfl
  · have nn : 0 ≤ dot t.ofLp t.ofLp := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [s.law, charFun_gaussianReal, Real.coe_toNNReal _ nn]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    simp [dot, Finset.sum_div, sq]

end Scores


/-- Correcting for possible atoms when passing to complements. -/
def back (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  if dot x x = 0 ∧ t ≤ 0 then 1-t else -t

theorem back_anti {x y : Fin n → ℝ} (h : dot x x = dot y y) {s t}
    (hst : s ≤ t) : back y t ≤ back x s := by
  unfold back
  rw [h]
  split_ifs with h1 h2 h2
  · linarith
  · exact (h2 ⟨h1.1, hst.trans h1.2⟩).elim
  · linarith
  · linarith

theorem law (h : Gram P A) :
    ∃ Z : S → Fin n → ℝ, Measurable Z ∧ P.map Z = normal n ∧
      ∀ x t, ∀ᵐ a ∂P, a ∉ A x (back x t) ↔ t ≤ dot (Z a) x := by
  obtain ⟨s⟩ := realize h
  refine ⟨s.Z, s.Zmeas, s.normal_Z h, fun x t => ?_⟩
  suffices he : ∀ᵐ a ∂P, (s.X x a < back x t ↔ t ≤ -s.X x a) by
    filter_upwards [he, s.proj h x, s.cut x (back x t)] with a h1 h2 h3
    change (a ∈ A x _) = (back x t ≤ s.X x a) at h3
    rw [h3, h2, not_le, h1]
  apply ae_of_ae_map (s.meas x).aemeasurable (p := fun z => z < back x t ↔ t ≤ -z)
  rw [s.law]
  unfold back
  have nn : 0 ≤ dot x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases nn.eq_or_lt with he|he
  · rw [← he, Real.toNNReal_zero, gaussianReal_zero_var]
    simp only [true_and, ae_dirac_eq, Filter.eventually_pure, neg_zero]
    split <;> constructor <;> intro <;> linarith
  · rw [ite_eq_right (fun hh => he.ne' hh.1)]
    have : NullSingletonClass (gaussianReal 0 (dot x x).toNNReal) :=
      nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr he).ne'
    filter_upwards [show ∀ᵐ z ∂(gaussianReal 0 (dot x x).toNNReal), z ≠ -t by simp [ae_iff]] with z hz
    exact ⟨fun h => by linarith, fun h => lt_of_le_of_ne (by linarith) hz⟩

end Gram
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
