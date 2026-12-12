module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Affine

/-!
# The straight path

Assume no pole on the open segment from 0 to 1. The two frames (`forward`
and `backward`) are solutions normalized at the respective ends 0 and 1;
their transition `straight` is computed in the middle. We give the
log-poly expansion to order zero, in particular the regularized
coefficients and limits when defined.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- The interior of the straight path is clear of poles. -/
def Clear : Prop := ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ∈ poleDomain p

section

variable {p} (hp : Clear p) {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem Clear.slit (x : ℝ) (hx : x ∈ Icc 0 1) :
    (t : ℂ) ∈ Tangent.slit p x := by
  apply slit_of_segment
  intro i hi
  rw [segment_eq_image]
  rintro ⟨u, hu, e⟩
  have hu' : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact hi (by simpa using e))
  have hs : (1-u)*x+u*t ∈ Ioo 0 1 :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.1) (mul_pos hu' ht.1), by
      nlinarith [hx.2, hu.2, mul_pos hu' (sub_pos.mpr ht.2)]⟩
  exact hp _ hs ⟨i, by simpa [Complex.real_smul] using e.symm⟩

theorem Clear.slit_zero : (t : ℂ) ∈ Tangent.slit p 0 := by
  simpa using hp.slit ht 0 (by simp)
theorem Clear.slit_one : (t : ℂ) ∈ Tangent.slit p 1 := by
  simpa using hp.slit ht 1 (by simp)

end

variable [Finite α]

def forward (t : ℝ) : Words ℂ α :=
  frame p 0 t (Real.log t)

def backward (t : ℝ) : Words ℂ α :=
  frame p 1 t (Real.log (1-t))

def straight : Words ℂ α :=
  Ring.inverse (backward p (1/2)) * forward p (1/2)

variable {p} (hp : Clear p)

section
variable {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem traverse_forward :
    IsTraverse p (0, 1) (t, 1) (forward p t) :=
  IsTraverse.anchor (.ofLog p (0, 1) _ (Real.log t) (hp.slit_zero ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log ht.1])) rfl

theorem traverse_backward :
    IsTraverse p (1, -1) (t, 1) (backward p t) :=
  IsTraverse.anchor (.ofLog p (1, -1) _ (Real.log (1-t)) (hp.slit_one ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr ht.2)])) rfl

theorem forward_deriv :
    HasCoeffDerivAt (forward p) (Tangent.coeff p t * forward p t) t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  unfold forward
  simpa using deriv_frame p 0 (z := Complex.ofReal) (w := fun t => Real.log t)
    (hp.slit_zero ht) h0 ((hasDerivAt_id' t).ofReal_comp)
    (by simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp)

theorem backward_deriv :
    HasCoeffDerivAt (backward p) (Tangent.coeff p t * backward p t) t := by
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  have hl := ((hasDerivAt_id' t).const_sub 1).log (sub_ne_zero.mpr ht.2.ne')
  unfold backward
  simpa using deriv_frame p 1 (z := Complex.ofReal) (w := fun t => Real.log (1-t))
    (hp.slit_one ht) h1 ((hasDerivAt_id' t).ofReal_comp)
    (by convert hl.ofReal_comp using 1; push_cast; rw [neg_div, ← div_neg, neg_sub])

theorem forward_deriv_cons (i l) :
    HasDerivAt (fun t => forward p t (i::l)) (forward p t l / (t - p i : ℂ)) t := by
  have h := forward_deriv hp ht (i::l)
  rw [Tangent.coeff, letters_mul _ _ _ _ (by simp)] at h
  simpa [div_eq_inv_mul] using h

theorem forward_letter (i) (h : p i = 0) :
    forward p t [i] = Real.log t := by
  rw [forward, frame_letter p 0 (hp.slit_zero ht), ite_eq_left h.symm]

end

private theorem half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num

include hp

theorem traverse_straight :
    IsTraverse p (0, 1) (1, -1) (straight p) :=
  (traverse_backward hp half_mem).inverse.mul (traverse_forward hp half_mem)

theorem shuffle_straight : IsShuffle (straight p) :=
  (traverse_straight hp).shuffle

theorem connection {t : ℝ} (ht : t ∈ Ioo 0 1) :
    forward p t = backward p t * straight p := by
  refine ode_unique (g := fun t => backward p t * straight p)
    isOpen_Ioo isPreconnected_Ioo half_mem ?_ (fun t => Tangent.coeff p t)
    (fun _ _ => by simp) (fun t ht => forward_deriv hp ht) ?_ ht
  · rw [straight, ← mul_assoc, Ring.mul_inverse_cancel _ (traverse_backward hp half_mem).unit, one_mul]
  · intro t ht
    rw [← mul_assoc]
    exact (backward_deriv hp ht).mul_const _

theorem straight_letter (i) (hi : p i = 0 ∨ p i = 1) :
    straight p [i] = 0 := by
  have eq := congrArg (fun v : Words ℂ α => v [i]) (connection hp half_mem)
  simp only [Series.mul_singleton, (traverse_straight hp).aug,
    (traverse_backward hp half_mem).aug, mul_one, one_mul] at eq
  have he : forward p (1/2) [i] = backward p (1/2) [i] := by
    rw [forward, backward, frame_letter p 0 (hp.slit_zero half_mem),
      frame_letter p 1 (hp.slit_one half_mem)]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hi with h|h <;> rw [h] <;> norm_num
  rw [he] at eq
  exact (add_eq_right.mp eq.symm)

theorem half_symm (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    relabel j (forward p (1/2)) = backward p (1/2) ∧
    relabel j (backward p (1/2)) = forward p (1/2) := by
  have ha : ∀ i, p i = ((-1 : ℂˣ) : ℂ) * p (j i) + 1 := by
    intro i; rw [h i]; simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [forward, backward, ← affine_frame ha (hp.slit_zero half_mem)]
    norm_num
  · rw [forward, backward, ← affine_frame ha (hp.slit_one half_mem)]
    norm_num

theorem straight_dual (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    straight p = antipode (relabel j (straight p)) := by
  obtain ⟨e, f⟩ := half_symm hp j h
  rw [straight, (traverse_backward hp half_mem).shuffle.inverse_eq_antipode,
    map_mul, relabel_antipode, e, f, antipode_mul, antipode_antipode]

omit hp

theorem tendsto_poly_log (P : Polynomial ℂ) :
    Tendsto (fun t : ℝ => P.eval (Real.log t : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
  have hn (n : ℕ) : Tendsto (fun t : ℝ => (Real.log t : ℂ)^n * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul ((-1)^n))
    rw [mul_zero, Complex.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.exp_log (show 0 < t from ht), ← mul_assoc, ← mul_pow]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree+1))
    (fun n _ => (hn n).const_mul (P.coeff n))

theorem frame_asymptotic (p : α ↪ ℂ) {x : ℂ} {r : ℝ → ℂ}
    (hr : r 0 = x) (hd : DifferentiableAt ℝ r 0) :
    Tendsto (fun t => frame p x (r t) (Real.log t) -
      exp ((Real.log t : ℂ) • residue p x)) (𝓝[>] 0) (𝓝 0) := by
  let g t := gauge p x (r t)
  let e t := exp ((Real.log t : ℂ) • residue p x)
  let d : Words ℂ α := of (fun l => deriv (fun t => g t l) 0)
  have g0 : g 0 = 1 := by simp [g, hr]
  have hg : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (g t - 1)) (𝓝[>] 0) (𝓝 d) := by
    rw [← g0]
    refine Series.tendsto_iff.mpr ?_
    intro l
    have df : DifferentiableAt ℝ (fun t => g t l) 0 :=
      (((analytic_gauge p x l) _ (show r 0 ∈ slit p x by
          rw [hr]; exact mem_slit p x)).differentiableAt.restrictScalars ℝ).comp _ hd
    simpa [Complex.real_smul, d] using df.hasDerivAt.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => (t : ℂ) • e t) (𝓝[>] 0) (𝓝 0) := by
    refine Series.tendsto_iff.mpr (fun l => ?_)
    simpa [e, eval_expPoly_apply, mul_comm] using tendsto_poly_log (expPoly (residue p x) l)
  have hm := hg.mul he
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h, sub_mul, one_mul]
  rfl

theorem forward_asymptotic_zero (p : α ↪ ℂ) :
    Tendsto (fun t => forward p t - exp ((Real.log t : ℂ) • residue p 0))
      (𝓝[>] 0) (𝓝 0) :=
  frame_asymptotic p Complex.ofReal_zero (by fun_prop)

include hp

theorem forward_asymptotic_one :
    Tendsto (fun t => forward p t -
      exp ((Real.log (1-t) : ℂ) • residue p 1) * straight p)
      (𝓝[<] 1) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).tendsto 1
        |>.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)

  have h := ((frame_asymptotic (x := 1) (r := fun t => ((1-t:ℝ) : ℂ))
    p (by simp) (by fun_prop)).comp h₁).mul_const (straight p)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [Function.comp_apply, sub_sub_cancel, sub_mul, connection hp ht]
  rfl

theorem forward_reg (l) :
    ∃ P : Polynomial ℂ, P.eval 0 = straight p l ∧
      Tendsto (fun t => forward p t l - P.eval (Real.log (1-t) : ℂ))
        (𝓝[<] 1) (𝓝 0) := by
  let Q := expPoly (residue p 1) * Series.map Polynomial.C (straight p)
  have he (w : ℂ) : (Q l).eval w = (exp (w • residue p 1) * straight p) l := by
    change (Polynomial.evalRingHom w) (Q l) = _
    unfold Q
    rw [← map_apply, map_mul, eval_expPoly, eval_map_C]
  refine ⟨Q l, by simp [he], ?_⟩
  simpa [he] using Series.tendsto_iff.mp (forward_asymptotic_one hp) l

omit hp

omit [Finite α] in
theorem exp_residue_vanish (p : α ↪ ℂ) (x w : ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ x) :
    exp (w • residue p x) l = 0 := by
  classical
  by_cases h : x ∈ poleDomain p
  · rw [residue_eq_zero p x h, smul_zero, exp_zero, one_apply, ite_eq_right]
    rintro rfl
    simp at hi
  · obtain ⟨j, hj⟩ := (not_not.mp h : x ∈ Set.range p)
    rw [residue_eq_X p x j hj.symm, exp, univariate_smul_X_apply, ite_eq_right]
    rintro ⟨he, _⟩
    rw [← he] at hi
    exact hne ((List.mem_replicate.mp hi).2 ▸ hj)

theorem forward_tendsto_zero (p : α ↪ ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ 0) :
    Tendsto (fun t => forward p t l) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Series.sub_apply, Series.zero_apply, sub_zero, fun w => exp_residue_vanish p _ w l i hi hne] using
    Series.tendsto_iff.mp (forward_asymptotic_zero p) l

include hp

theorem forward_tendsto_one (i l) (hne : p i ≠ 1) :
    Tendsto (fun t => forward p t (i::l)) (𝓝[<] 1) (𝓝 (straight p (i::l))) := by
  have he (w : ℂ) : (exp (w • residue p 1) * straight p) (i::l) = straight p (i::l) := by
    rw [mul_apply _ _ (by simp), sum_splits_cons]
    rw [Finset.sum_eq_zero (fun _ _ => ?_)]
    · simp [← aug_apply]
    · rw [exp_residue_vanish _ _ _ _ i (by simp) hne, zero_mul]
  have h := Series.tendsto_iff.mp (forward_asymptotic_one hp) (i::l)
  simp only [Series.sub_apply, Series.zero_apply, he] at h
  simpa using h.add_const (straight p (i::l))

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

/-- The letters for the polylogarithms `Li_n ξ`.
In the MZV case `ξ=1`, giving poles zero and one. -/
def liPole (ξ : kˣ) : Bool ↪ k where
  toFun b := if b then (ξ : k)⁻¹ else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp
    exact ξ.ne_zero.symm

@[simp] theorem liPole_false (ξ : kˣ) : liPole ξ false = 0 := rfl

@[simp] theorem liPole_true (ξ : kˣ) : liPole ξ true = (ξ : k)⁻¹ := rfl

namespace Tangent

theorem liPole_clear (ξ : ℂˣ) (h : ‖(ξ : ℂ)‖ ≤ 1) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · rw [liPole_true]
    intro he
    have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
    rw [he, norm_inv] at ht'
    have := one_le_inv₀ (norm_pos_iff.mpr ξ.ne_zero)
    exact ht'.not_ge (this.mpr h)

end Tangent
end OAI.NumberTheory.Transcendence.Curves
