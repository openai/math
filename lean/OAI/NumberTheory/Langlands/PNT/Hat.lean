module
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A trapezoidal cutoff with Laplace transform identities and estimates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

/-- Plateau from `1/2` to `s`, then falls to zero at `t`. -/
structure Hat where
  s : ℝ
  t : ℝ
  hs : 1/2 ≤ s
  lt : s < t

namespace Hat

open Analysis.Langlands
open intervalIntegral Complex Set
variable (H : Hat)

lemma t_pos : 0 < H.t := by linarith [H.hs, H.lt]

def f (x : ℝ) : ℝ :=
  max 0 (min (min 1 (4*x-1)) ((H.t-x)/(H.t-H.s)))

@[fun_prop] lemma cont : Continuous H.f := by unfold f; fun_prop

variable {x : ℝ}

lemma nonneg (x : ℝ) : 0 ≤ H.f x := le_max_left ..

lemma le_one (x : ℝ) : H.f x ≤ 1 :=
  max_le zero_le_one ((min_le_left ..).trans (min_le_left ..))

lemma left (hx : x ≤ 1/4) : H.f x = 0 :=
  max_eq_left ((min_le_left ..).trans ((min_le_right ..).trans (by linarith)))

lemma right (hx : H.t ≤ x) : H.f x = 0 :=
  max_eq_left ((min_le_right ..).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [H.lt])))

private lemma high (hx : x ≤ H.s) : 1 ≤ (H.t-x)/(H.t-H.s) :=
  (le_div_iff₀ (by linarith [H.lt])).mpr (by linarith)

lemma rising (ha : 1/4 ≤ x) (hb : x ≤ 1/2) : H.f x = 4*x-1 := by
  have hu : 4*x-1 ≤ 1 := by linarith
  rw [f, min_eq_right hu, min_eq_left (hu.trans (H.high (hb.trans H.hs))),
    max_eq_right (by linarith)]

lemma plateau (ha : 1/2 ≤ x) (hb : x ≤ H.s) : H.f x = 1 := by
  have hu : 1 ≤ 4*x-1 := by linarith
  rw [f, min_eq_left hu, min_eq_left (H.high hb), max_eq_right zero_le_one]

lemma falling (ha : H.s ≤ x) (hb : x ≤ H.t) : H.f x = (H.t-x)/(H.t-H.s) := by
  have hu : 1 ≤ 4*x-1 := by linarith [H.hs]
  have hv : (H.t-x)/(H.t-H.s) ≤ 1 :=
    (div_le_iff₀ (by linarith [H.lt])).mpr (by linarith)
  rw [f, min_eq_left hu, min_eq_right hv,
    max_eq_right (div_nonneg (by linarith) (by linarith [H.lt]))]

lemma mem {x : ℝ} (hx : H.f x ≠ 0) : x ∈ Ioo (1/4) H.t :=
  ⟨lt_of_not_ge fun h => hx (H.left h), lt_of_not_ge fun h => hx (H.right h)⟩

def L (z : ℂ) : ℂ := laplace (fun x => (H.f x : ℂ)) z

private lemma L_eq (z : ℂ) :
    H.L z = ∫ x in (1/4:ℝ)..H.t, exp (z*x) * (H.f x : ℂ) := by
  rw [integral_of_le (by linarith [H.hs, H.lt]), L, laplace]
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  have : H.f x = 0 := by
    by_contra ne; exact hx (Ioo_subset_Ioc_self (H.mem ne))
  simp [this]

def avg (z : ℂ) (a b : ℝ) : ℂ :=
  ((b : ℂ)-a)⁻¹ * ∫ x in a..b, exp (z*x)

private lemma der (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
  have h := ofRealCLM.hasDerivAt (x := x)
  rw [ofRealCLM_apply, ofReal_one] at h; exact h

private lemma exp_der (z : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (z*x)) (z * exp (z*x)) x := by
  rw [mul_comm]
  simpa using ((der x).const_mul z).cexp

lemma z_avg (z : ℂ) (a b : ℝ) :
    z * avg z a b = ((b : ℂ)-a)⁻¹ * (exp (z*b) - exp (z*a)) := by
  rw [avg, mul_left_comm, ← integral_const_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => exp_der z x)
    ((by fun_prop : Continuous (fun x : ℝ => z * exp (z*x))).intervalIntegrable ..)]


private lemma part (z : ℂ) {a b : ℝ} (hab : a ≤ b) (u : ℝ → ℂ) (k : ℂ)
    (hu : ∀ x ∈ Icc a b, (H.f x : ℂ) = u x) (hd : ∀ x, HasDerivAt u k x) :
    z * (∫ x in a..b, exp (z*x) * (H.f x : ℂ)) =
      H.f b * exp (z*b) - H.f a * exp (z*a) - k * ∫ x in a..b, exp (z*x) := by
  rw [← integral_const_mul, ← integral_const_mul,
    hu a ⟨le_rfl, hab⟩, hu b ⟨hab, le_rfl⟩,
    ← integral_mul_deriv_eq_deriv_mul (fun x _ => hd x) (fun x _ => exp_der z x)
      intervalIntegrable_const
      ((by fun_prop : Continuous (fun x : ℝ => z * exp (z*x))).intervalIntegrable ..)]
  refine integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hab] at hx
  rw [hu x hx]; ring

lemma z_L (z : ℂ) :
    z * H.L z = avg z H.s H.t - avg z (1/4) (1/2) := by
  have c : Continuous (fun x : ℝ => exp (z*x) * (H.f x : ℂ)) := by fun_prop
  have add (a b d : ℝ) := integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (c.intervalIntegrable a b) (c.intervalIntegrable b d)
  rw [H.L_eq, ← add _ H.s, ← add _ (1/2), mul_add, mul_add,
    H.part z (a := 1/4) (b := 1/2) (by norm_num) (fun x => 4*x-1) 4
      (fun x hx => by rw [H.rising hx.1 hx.2]; simp)
      (fun x => by simpa using ((der x).const_mul 4).sub_const 1),
    H.part z H.hs (fun _ => 1) 0
      (fun x hx => by rw [H.plateau hx.1 hx.2]; simp) (fun x => hasDerivAt_const ..),
    H.part z H.lt.le (fun x => ((H.t : ℂ)-x)/(H.t-H.s)) (-((H.t : ℂ)-H.s)⁻¹)
      (fun x hx => by rw [H.falling hx.1 hx.2]; simp)
      (fun x => by
        simpa [div_eq_mul_inv] using ((der x).const_sub (H.t : ℂ)).div_const ((H.t : ℂ)-H.s)),
    H.left le_rfl, H.right le_rfl, avg, avg]
  norm_num; ring

section
variable {z : ℂ} {β a b : ℝ}

private lemma e_le (hβ : 0 ≤ β) (hz : z.re ≤ β) (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖exp (z*a)‖ ≤ Real.exp (β*b) := by
  rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul hz hab ha hβ)

lemma L_le (hβ : 0 ≤ β) (hz : z.re ≤ β) :
    ‖H.L z‖ ≤ Real.exp (β * H.t) * H.t := by
  have ha : 1/4 ≤ H.t := by linarith [H.hs, H.lt]
  rw [L_eq]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (β*H.t)) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le ha] at hx
    rw [norm_mul, norm_real, Real.norm_of_nonneg (H.nonneg x)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (H.le_one x)).trans
      (e_le hβ hz (by linarith [hx.1]) hx.2)
  · gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]; linarith

lemma norm_avg_le (hβ : 0 ≤ β) (hz : z.re ≤ β) (ha : 0 ≤ a) (hab : a < b) :
    ‖avg z a b‖ ≤ Real.exp (β*b) := by
  rw [avg, norm_mul, norm_inv, ← ofReal_sub, norm_real, Real.norm_of_nonneg
    (sub_nonneg.mpr hab.le), inv_mul_le_iff₀ (sub_pos.mpr hab), mul_comm]
  simpa [abs_of_pos (sub_pos.mpr hab)] using norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => exp (z*x)) (a := a) (b := b) (C := Real.exp (β*b))
    (fun x hx => by
      rw [uIoc_of_le hab.le] at hx
      exact e_le hβ hz (ha.trans hx.1.le) hx.2)

lemma norm_z_avg_le (hβ : 0 ≤ β) (hz : z.re ≤ β) (ha : 0 ≤ a) (hab : a < b) :
    ‖z * avg z a b‖ ≤ 2 * Real.exp (β*b) * (b-a)⁻¹ := by
  rw [z_avg, norm_mul, norm_inv, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hab.le), mul_comm]
  have := sub_pos.mpr hab
  gcongr
  rw [two_mul]
  exact (norm_sub_le ..).trans
    (add_le_add (e_le hβ hz (by linarith) le_rfl) (e_le hβ hz ha hab.le))

lemma L_le' (hβ : 0 ≤ β) (hz : z.re ≤ β) :
    ‖z‖ * ‖H.L z‖ ≤ 2 * Real.exp (β * H.t) := by
  rw [← norm_mul, z_L, two_mul]
  refine (norm_sub_le ..).trans (add_le_add (norm_avg_le hβ hz (by linarith [H.hs]) H.lt)
    ((norm_avg_le hβ hz (by norm_num) (by norm_num)).trans ?_))
  gcongr; exact H.hs.trans H.lt.le

lemma L_sq (hβ : 0 ≤ β) (hz : z.re ≤ β) :
    ‖z‖^2 * ‖H.L z‖ ≤
      2 * Real.exp (β * H.t) * (H.t-H.s)⁻¹ + 8 * Real.exp (β * (1/2)) := by
  rw [sq, mul_assoc, ← norm_mul, ← norm_mul, z_L, mul_sub]
  refine (norm_sub_le ..).trans (add_le_add (norm_z_avg_le hβ hz (by linarith [H.hs]) H.lt)
    ((norm_z_avg_le hβ hz (by norm_num) (by norm_num)).trans ?_))
  exact le_of_eq (by ring)

lemma L_le'' (hβ : 0 ≤ β) (hz : z.re ≤ β) (hδ : H.t-H.s ≤ 1) :
    ‖z‖^2 * ‖H.L z‖ ≤ 10 * Real.exp (β * H.t) * (H.t-H.s)⁻¹ := by
  refine (H.L_sq hβ hz).trans ?_
  rw [show (10:ℝ)=2+8 by norm_num, add_mul, add_mul]
  refine add_le_add le_rfl ?_
  nth_rw 1 [← mul_one (8 * _)]
  gcongr
  · exact H.hs.trans H.lt.le
  · exact (one_le_inv₀ (sub_pos.mpr H.lt)).mpr hδ

lemma L_main (hz : z.re = 1) :
    ‖H.L z - exp (z*H.s) / z‖ ≤ Real.exp H.t * (H.t-H.s) + Real.exp (1/2) := by
  have zl : 1 ≤ ‖z‖ := hz ▸ re_le_norm z
  have zn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  let K := ∫ x in H.s..H.t, exp (z*x) * (H.f x : ℂ)
  have he : H.L z - exp (z*H.s) / z = K - avg z (1/4) (1/2) / z := by
    apply mul_left_cancel₀ zn
    rw [mul_sub, z_L, mul_div_cancel₀ _ zn, mul_sub, mul_div_cancel₀ _ zn,
      H.part z H.lt.le (fun x => ((H.t : ℂ)-x)/(H.t-H.s)) (-((H.t : ℂ)-H.s)⁻¹)
        (fun x hx => by rw [H.falling hx.1 hx.2]; simp)
        (fun x => by
          simpa [div_eq_mul_inv] using ((der x).const_sub (H.t : ℂ)).div_const ((H.t : ℂ)-H.s)),
      H.right le_rfl, H.plateau H.hs le_rfl, ofReal_zero, ofReal_one, avg]
    ring
  rw [he]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [← abs_of_pos (sub_pos.mpr H.lt)]
    apply norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le H.lt.le] at hx
    rw [norm_mul, norm_real, Real.norm_of_nonneg (H.nonneg x)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (H.le_one x)).trans ?_
    simpa using e_le zero_le_one hz.le (by linarith [H.hs, hx.1]) hx.2
  · rw [norm_div]
    refine (div_le_self (norm_nonneg _) zl).trans ?_
    simpa using norm_avg_le (a := 1/4) (b := 1/2) zero_le_one hz.le (by norm_num) (by norm_num)

lemma L_integrated :
    ‖(H.t-H.s : ℂ) * H.L 1 - exp H.t‖ ≤ Real.exp H.s + Real.exp (1/2) * (H.t-H.s) := by
  have ne : (H.t : ℂ)-H.s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast H.lt.ne')
  have h := z_avg 1 H.s H.t
  simp only [one_mul] at h
  rw [← one_mul (H.L 1), z_L, h, mul_sub, mul_inv_cancel_left₀ ne, sub_right_comm,
    sub_self_fancy]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · simp
  · rw [norm_mul, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr H.lt.le),
      mul_comm]
    gcongr
    · linarith [H.lt]
    · simpa using norm_avg_le (a := 1/4) (b := 1/2) zero_le_one
        (show (1 : ℂ).re ≤ 1 from le_rfl) (by norm_num) (by norm_num)
where
  sub_self_fancy (x y : ℂ) : x-y-x = -y := by ring

end
end Hat
end OAI.NumberTheory.Langlands.PNT
