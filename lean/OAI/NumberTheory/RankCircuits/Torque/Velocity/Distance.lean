module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open MeasureTheory Filter Topology

def hinge (x : ℝ) : ℝ := (max x 0)^2
lemma hinge_mono : Monotone hinge :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right ..) (max_le_max_right 0 h) 2
lemma hinge_split (x y : ℝ) : hinge (x-y) + hinge (y-x) = (x-y)^2 := by
  unfold hinge
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
lemma hinge_taylor (x c : ℝ) :
    |hinge (x+c) - hinge x - 2*c*max x 0| ≤ c^2 := by
  unfold hinge
  rw [abs_le]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    rcases le_total (x+c) 0 with k|k
    · rw [max_eq_right k]
      constructor <;> nlinarith
    · rw [max_eq_left k]
      constructor <;> nlinarith
  · rw [max_eq_left h]
    rcases le_total (x+c) 0 with k|k
    · rw [max_eq_right k]
      constructor <;> nlinarith [sq_nonneg (x+c)]
    · rw [max_eq_left k]
      constructor <;> nlinarith

lemma quadratic_zero (d : ℝ → ℝ → ℝ) (add : ∀ s t u, d s u = d s t + d t u)
    {C : ℝ} (bound : ∀ s t, |d s t| ≤ C*(t-s)^2) (s t : ℝ) : d s t = 0 := by
  have g (n : ℕ) : |d s t| ≤ (1/2)^n*(C*(t-s)^2) := by
    induction n generalizing s t with
    | zero => simpa using bound s t
    | succ n ih =>
      rw [add s ((s+t)/2) t,pow_succ]
      exact (abs_add_le ..).trans ((add_le_add (ih ..) (ih ..)).trans (le_of_eq (by ring)))
  have h : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' (h.mul_const _) g

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {a : ℝ}
lemma HasMean.scale (h : HasMean μ f a) (c : ℝ) :
    HasMean μ (fun x => c * f x) (c*a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul,h.val]⟩

lemma HasMean.near [IsProbabilityMeasure μ] (h : HasMean μ f a)
    (meas : Measurable g) {C : ℝ} (b : ∀ x, |g x - f x| ≤ C) :
    Integrable g μ ∧ |(∫ x, g x ∂μ) - a| ≤ C := by

  have p : ∀ᵐ x ∂μ, ‖g x - f x‖ ≤ C := .of_forall fun x => by
    rw [Real.norm_eq_abs]; exact b x
  have hi : Integrable (g - f) μ :=
    .of_bound (meas.aestronglyMeasurable.sub h.1.aestronglyMeasurable) C p
  have k : Integrable g μ := by simpa using hi.add h.1
  refine ⟨k,?_⟩
  have H := norm_integral_le_of_norm_le_const p
  rw [integral_sub k h.1,h.val] at H
  simpa using H

lemma hasMean_increments {F : ℝ → X → ℝ} {Q : ℝ → ℝ} {C : ℝ}
    (bound : ∀ s t, Integrable (fun x => F t x - F s x) μ ∧
      |(∫ x, F t x - F s x ∂μ) - (Q t - Q s)| ≤ C*(t-s)^2)
    (s t : ℝ) :
    HasMean μ (fun x => F t x - F s x) (Q t - Q s) := by
  refine ⟨(bound s t).1, sub_eq_zero.mp (quadratic_zero _ ?_ (fun a b => (bound a b).2) s t)⟩
  intro a b c
  have h := integral_add (bound b c).1 (bound a b).1
  simp only [sub_add_sub_cancel] at h
  rw [h]
  ring

end

namespace Plane
variable {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) {f g : Label}

lemma mean_hinge (h : PL f) (k : PL g) :
    HasMean A.law (fun z => hinge (f z - g z)) (D (A.render f ⊔ A.render g) (A.render g)) := by
  let F t z := hinge (f z - g z + t)
  let Q t := D (shift (A.render f) t ⊔ A.render g) (A.render g)
  have meas (t) : Measurable (F t) :=
    (((h.sub k).add (PL.const t)).sup (PL.const 0)).cont.measurable.pow_const _
  have inc : ∀ s t, HasMean A.law (fun z => F t z - F s z) (Q t - Q s) := by
    refine hasMean_increments (C := 2) (fun s t => ?_)
    have hs := h.add (PL.const s)
    have m := ((A.mean (hs.sup k)).sub (A.mean k)).scale (2*(t-s))
    rw [A.render_sup hs k,A.render_shift h] at m
    obtain ⟨i,b⟩ := m.near ((meas t).sub (meas s)) (C := (t-s)^2) (fun z => by
      change |F t z - F s z - 2*(t-s)*(max (f z+s) (g z) - g z)| ≤ _
      unfold F
      rw [← max_sub_sub_right,sub_self,show f z+s-g z = f z-g z+s by ring,
        show f z-g z+t = f z-g z+s+(t-s) by ring]
      exact hinge_taylor ..)
    refine ⟨i, ?_⟩
    have d := D_taylor (shift (A.render f) s) (A.render g) (t-s)
    rw [shift_add,add_sub_cancel] at d
    rw [two_mul]
    exact le_trans (abs_sub_le ..) (add_le_add b ((abs_sub_comm ..).trans_le d))

  suffices HasMean A.law (F 0) (Q 0) by simpa [F,Q]
  refine HasMean.monotone_limit (fun n => inc (-n) 0) ?_ ?_ (meas _) ?_ ?_
  · intro n z
    exact sub_nonneg.mpr (hinge_mono (by simp))
  · intro i j hij z
    exact sub_le_sub_left (hinge_mono (add_le_add le_rfl (neg_le_neg (Nat.cast_le.mpr hij)))) _
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z - g z))]
      with n hn
    have e : F (-n) z = 0 := by
      unfold F hinge
      rw [← sub_eq_add_neg,max_eq_right (sub_nonpos.mpr hn)]
      norm_num
    rw [e, sub_zero]
  · have L := (tail_limit (A.render f) (A.render g)).const_sub (Q 0)
    rwa [sub_zero] at L

theorem distance (h : PL f) (k : PL g) :
    HasMean A.law (fun z => (f z - g z)^2) (D (A.render f) (A.render g)) := by
  have p := (A.mean_hinge h k).add (A.mean_hinge k h)
  simp only [hinge_split] at p
  rw [sup_comm (A.render g),D_sym _ (A.render f),add_comm,D_top] at p
  exact p

lemma square (h : PL f) :
    HasMean A.law (fun z => (f z)^2) (D (A.render f) 0) := by
  simpa using A.distance h (PL.const 0)

lemma product (h : PL f) (k : PL g) :
    HasMean A.law (fun z => f z * g z) (pair (A.render f) (A.render g)) := by
  convert ((((A.square h).add (A.square k)).sub (A.distance h k)).scale (1/2)) using 1
  · funext z; ring
  · unfold pair; ring

end Plane
end OAI.NumberTheory.RankCircuits.Velo
