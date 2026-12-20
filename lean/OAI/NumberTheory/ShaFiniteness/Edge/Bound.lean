module

public import OAI.NumberTheory.ShaFiniteness.Edge.Moment
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
# Exponential moment bounds on flag displacements via call prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Real

private lemma kernel (x d : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => exp s * max (x - (r*s+d)) 0) ∧
    ∫ s, exp s * max (x - (r*s+d)) 0 = (r * exp (-d/r)) * exp (r⁻¹*x) := by
  let f := (Set.Ioi (0:ℝ)).indicator (fun t => exp (-t) * t)
  have hf : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simpa using GammaIntegral_convergent (by norm_num : (0:ℝ)<1+1)
  have h1 : ∫ t, f t = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    have h := Gamma_nat_eq_factorial 1
    rw [Gamma_eq_integral (by norm_num)] at h
    simpa using h
  let u := -d/r+r⁻¹*x
  have e (s) : exp s * max (x - (r*s+d)) 0 = (r * exp u) * f (u-s) := by
    rw [show x - (r*s+d) = r*(u-s) by unfold u; field_simp; ring]
    unfold f
    rcases lt_or_ge 0 (u-s) with hs | hs
    · rw [max_eq_left (mul_nonneg hr.le hs.le), Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
        ← show exp u * exp (-(u-s)) = exp s by rw [← exp_add]; ring_nf]
      ring
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr.le hs),
        Set.indicator_of_notMem (Set.notMem_Ioi.mpr hs), mul_zero, mul_zero]
  simp only [e]
  refine ⟨(hf.comp_sub_left u).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_left_eq_self, h1, mul_one, mul_assoc, ← exp_add]

/-- Exponential moment bound. The exponent on the displacement is `r⁻¹` and
we allow a displacement budget `d`. Thus `r=d=1` gives mgf bound `exp 1`. -/
structure Bnd {X : Type*} [WBT X] (x y : X) (r d : ℝ) : Prop where
  pos : 0 < r
  moment : Moment (displ x y) r⁻¹ (d/r)

variable {X : Type*} [WBT X] {x y z : X} {r d : ℝ}

def tent (x y : X) (r d s : ℝ) : ℝ := exp s * call x y (r*s+d)

lemma tent_meas (x y : X) (r d : ℝ) : Measurable (tent x y r d) :=
  (continuous_exp.mul (continuous_call.comp (show Continuous
    (fun s => (x,y,r*s+d)) by fun_prop))).measurable

lemma tent_nonneg (x y : X) (r d s : ℝ) : 0 ≤ tent x y r d s :=
  mul_nonneg (exp_pos _).le (call_nonneg ..)

namespace Bnd

lemma weaken (h : Bnd x y r d) {a} (ha : d ≤ a) : Bnd x y r a :=
  ⟨h.pos, h.moment.weaken (div_le_div_of_nonneg_right ha h.pos.le)⟩

variable [LawTheory X]

lemma tent_iff (hr : 0 < r) (a) :
    Bnd x y r d ↔ Bill volume (tent x y r a) (r * exp ((d-a)/r)) := by
  have e : tent x y r a = fun s => ∫ t, exp s * max (t - (r*s+a)) 0 ∂displ x y := by
    funext s
    rw [tent, integral_const_mul, ← displ_call, strike]
  rw [e, ← Bill.swap_iff (fun t s => exp s * max (t - (r*s+a)) 0)
    (by unfold Function.uncurry; fun_prop) (by intros; positivity)
    (fun t => (kernel t a hr).1)
    (fun s => (((displ_int x y).sub (integrable_const _)).sup
      (integrable_const _)).const_mul _)]
  simp only [(kernel _ _ hr).2]
  rw [show (d-a)/r = -a/r + d/r by ring, exp_add, ← mul_assoc, Bill.scale_iff (by positivity)]
  exact ⟨(·.moment), (fun h => ⟨hr,h⟩)⟩

lemma bill_iff (hr : 0 < r) : Bnd x y r d ↔ Bill volume (tent x y r d) r := by
  simpa using tent_iff (x := x) (y := y) (d := d) hr d

lemma bill (h : Bnd x y r d) : Bill volume (tent x y r d) r :=
  (bill_iff h.pos).mp h

/-- Exponential triangle inequality, adding temperature and budget. -/
lemma trans {s a} (h : Bnd x y r d) (k : Bnd y z s a) : Bnd x z (r+s) (d+a) := by
  refine (bill_iff (add_pos h.pos k.pos)).mpr
    ((h.bill.add k.bill).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, tent, ← mul_add, show (r+s)*u+(d+a) = (r*u+d)+(s*u+a) by ring]
  exact mul_le_mul_of_nonneg_left (call_triangle ..) (exp_pos _).le

lemma mono_left (h : Bnd x y r d) (hle : x ≤ z) : Bnd z y r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, call_left, call_left]
  exact mul_le_mul_of_nonneg_left (gap_anti_right _ hle) (exp_pos _).le

omit [LawTheory X] in
private lemma union_call {ι : Type*} (x : X) (y : ι → X) {s : Finset ι} (hs : s.Nonempty)
    (t : ℝ) : call x (s.sup' hs y) t ≤ ∑ i ∈ s, call x (y i) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    have h := call_sort x x (y a) (s.sup' hs y) t
    rw [inf_idem, sup_idem] at h
    exact (le_add_of_nonneg_left (call_nonneg ..)).trans h

/-- Exponential union bound for joins; no classicality of the family needed. -/
lemma union {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → X} (h : ∀ i, Bnd x (y i) r d) :
    Bnd x (Finset.univ.sup' Finset.univ_nonempty y) r (d + r * log (Nat.card ι)) := by
  have hr := (h (Classical.arbitrary ι)).pos
  rw [tent_iff hr d, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne',
    Nat.card_eq_fintype_card, exp_log (by positivity)]
  have k := Bill.sum (fun i => (h i).bill)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at k
  refine k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_
  simp only [tent, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (union_call ..) (exp_pos _).le

lemma of_le (hn : rate X = 1) (hr : 0 < r) (h : y ≤ shift x d) : Bnd x y r d := by
  have ae : ∀ᵐ t ∂displ x y, exp (r⁻¹*t) ≤ exp (d/r) := by
    rw [div_eq_inv_mul]
    exact (displ_le h).mono fun _ ht => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (by positivity))
  refine ⟨hr, ⟨(integrable_const (exp (d/r))).mono' (by fun_prop) (by simpa using ae), ?_⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    (integrable_const _) ae).trans_eq ?_
  rw [integral_const, displ_mass, hn, one_smul]

lemma self (hn : rate X = 1) (hr : 0 < r) (x : X) : Bnd x x r 0 :=
  of_le hn hr (by rw [shift_zero])

omit [LawTheory X] in
lemma gaussian (hr : 0 < r) {v : NNReal} (h : displ x y = gaussianReal 0 v) :
    Bnd x y r (v / (2*r)) := by
  refine ⟨hr, ?_⟩
  rw [h, show (v:ℝ)/(2*r)/r = v * r⁻¹^2 / 2 by ring]
  exact Moment.gaussian ..

end Bnd
end OAI.NumberTheory.ShaFiniteness.Edge
