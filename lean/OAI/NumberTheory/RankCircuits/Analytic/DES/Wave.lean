module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Scale

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta
open Complex (ofReal)

variable (K : Type) [Field K] [NumberField K]

/-- Spectrum reflection. -/
def reflect : Spectrum K ≃ Spectrum K :=
  Equiv.sigmaCongr (Equiv.subLeft 1) fun z => finCongr (by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := normxi K) (g := fun x => 1-x)
      (z₀ := z) (by fun_prop) (by simp)
    rw [show normxi K ∘ (fun x => 1-x) = normxi K by ext1; simp [normxi, xi_symm]] at h
    exact congrArg ENat.toNat h)

lemma reflect_z (w) : (reflect K w).z = 1-w.z := rfl

/-- Complex weight of a zero. -/
def coin (z : ℂ) := (z * (1-z))⁻¹

lemma norm_coin {K : Type} [Field K] [NumberField K] (w : Spectrum K) :
    ‖coin w.z‖ = w.mass := by rw [coin, norm_inv, norm_mul, Spectrum.mass, one_div]

def ph (x : ℝ) (z : ℂ) := Complex.exp (log x * z)

lemma norm_ph (x : ℝ) (z : ℂ) : ‖ph x z‖ = exp (log x * z.re) := by
  rw [ph,Complex.norm_exp,Complex.re_ofReal_mul]

lemma norm_ph_bound {x : ℝ} (hx : 0 < x) {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1) :
    ‖ph x z‖ ≤ max 1 x := by
  rw [norm_ph]
  rcases le_total (log x) 0 with l | l
  · exact (exp_le_one_iff.mpr (by cash)).trans (le_max_left ..)
  · have h := exp_le_exp.mpr (show log x * z.re ≤ log x by cash)
    rw [exp_log hx] at h
    exact h.trans (le_max_right ..)

def ray (x y : ℝ) (z : ℂ) :=
  coin z * (ph x z * ph y (1-z) - (x+y)/2)

/-- Symmetric wave kernel. -/
def lens (x y : ℝ) := ∑' w : Spectrum K, ray x y w.z

lemma ray_symm (x y : ℝ) (z : ℂ) :
    ray y x (1-z) = ray x y z := by
  rw [ray, coin, sub_sub_cancel, mul_comm (1-z), add_comm (y:ℂ), mul_comm (ph y _)]
  rfl

lemma lens_symm (x y : ℝ) : lens K x y = lens K y x := by
  symm
  unfold lens
  rw [← (reflect K).tsum_eq]
  simp_rw [reflect_z, ray_symm]

lemma ph_pow {x : ℝ} (hx : 0 < x) (z : ℂ) : (x:ℂ)^z = ph x z :=
  (congrArg (fun r : ℝ => (r:ℂ)^z) (exp_log hx).symm).trans (phase_eq ..)

lemma ratio_prod {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    x * ph (y/x) (1-z) = ph x z * ph y (1-z) := by
  unfold ph
  rw [log_div hy.ne' hx.ne', Complex.ofReal_sub]
  nth_rw 1 [show (x:ℂ) = Complex.exp (log x) by rw [← Complex.ofReal_exp, exp_log hx]]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

variable [IsGalois ℚ K] {x y : ℝ}

lemma lens_sum (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun w : Spectrum K => ray x y w.z) (lens K x y) := by
  apply Summable.hasSum
  set c := ‖((x:ℂ)+y)/2‖
  refine ((summable_mass K).mul_right (max 1 x * max 1 y + c)).of_norm_bounded ?_
  intro w
  rw [ray,norm_mul,norm_coin]
  apply mul_le_mul_of_nonneg_left _ w.mass_pos.le
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  have hy' := (reflect K w).strip
  rw [reflect_z] at hy'
  gcongr
  · exact norm_ph_bound hx w.strip.1 w.strip.2
  · exact norm_ph_bound hy hy'.1 hy'.2

lemma lens_wave (hy : 0 < y) (le : y ≤ x) :
    lens K x y = x * waves K (y/x) := by
  have hx := hy.trans_le le
  have p := div_pos hy hx
  have h := ((lens_sum K hx hy).add (lens_sum K hy hx)).div_const (2:ℂ)
  rw [← lens_symm K x y, add_self_div_two] at h
  refine h.unique (((waves_sum K ⟨p.le,(div_le_one hx).mpr le⟩).mul_left (x:ℂ)).congr_fun ?_)
  intro w
  have h' := ratio_prod hx hy (1-w.z)
  rw [sub_sub_cancel] at h'
  rw [ray, ray, coin, mul_comm (ph y w.z), ← h', ← ratio_prod hx hy,
    Spectrum.signal, ph_pow p, ph_pow p]
  rw [← mul_div_assoc (x:ℂ), mul_sub (x:ℂ), show (x:ℂ) * ofReal (y/x) = y by
    exact_mod_cast mul_div_cancel₀ _ hx.ne']
  rw [mul_assoc (2:ℂ), ← div_div]
  ring


def glass (x y : ℝ) := (lens K x y).re

omit [IsGalois ℚ K] in
lemma glass_symm (x y : ℝ) : glass K x y = glass K y x := congrArg _ (lens_symm K x y)

lemma lens_explicit (hy : 0 < y) (le : y ≤ x) :
    lens K x y = ofReal (
      (x-y)*(log y-log x+offsetTerm K) +
        d K / 2 * x * arch (k K) (y/x) + x*ramps K (y/x)) := by
  have hx := hy.trans_le le
  rw [lens_wave K hy le, explicit K ⟨div_pos hy hx,(div_le_one hx).mpr le⟩,
    log_div hy.ne' hx.ne', ← Complex.ofReal_mul]
  congr 1
  cash [log y-log x, (y/x)*(log y-log x+offsetTerm K)]

lemma glass_explicit (hy : 0 < y) (le : y ≤ x) :
    glass K x y =
      (x-y)*(log y-log x+offsetTerm K) +
        d K / 2 * x * arch (k K) (y/x) + x*ramps K (y/x) := by
  rw [glass,lens_explicit K hy le,Complex.ofReal_re]

lemma glass_sum (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun w : Spectrum K => ray x y w.z) (ofReal (glass K x y)) := by
  have eg : ofReal (glass K x y) = lens K x y := by
    rcases le_total y x with xy | xy
    · rw [glass_explicit K hy xy,lens_explicit K hy xy]
    · rw [glass_symm,lens_symm,glass_explicit K hx xy,lens_explicit K hx xy]
  rw [eg]
  exact lens_sum K hx hy

lemma glass_self (hx : 0 < x) : glass K x x = 0 := by
  have h : waves K 1 = 0 := by
    simp [waves, Spectrum.signal]
  rw [glass, lens_wave K hx le_rfl, div_self hx.ne', h, mul_zero, Complex.zero_re]

def u (A : Band) := A.a⁻¹
def v (A : Band) := A.b⁻¹

lemma vp (A : Band) : 0 < v A := inv_pos.mpr A.pos'
lemma vu (A : Band) : v A < u A := inv_lt_inv₀ A.pos' A.pos |>.mpr A.lt
lemma up (A : Band) : 0 < u A := (vp A).trans (vu A)

def flash (A : Band) (z : ℂ) := ph (u A) z - ph (v A) z

def corners (A B : Band) (g : ℝ → ℝ → ℝ) :=
  g (u A) (u B) - g (v A) (u B) - g (u A) (v B) + g (v A) (v B)

def toll (A B : Band) (z : ℂ) := coin z * flash A z * flash B (1-z)

lemma corners_sum (A B : Band) :
    HasSum (fun w : Spectrum K => toll A B w.z) (ofReal (corners A B (glass K))) := by
  rw [corners,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub]
  refine ((((glass_sum K (up A) (up B)).sub (glass_sum K (vp A) (up B))).sub
    (glass_sum K (up A) (vp B))).add (glass_sum K (vp A) (vp B))).congr_fun (fun w => ?_)
  unfold ray toll flash
  ring

lemma u_shift (A : Band) (i : ℝ) : u (shift A i) = exp (-i) * u A := by
  rw [u, u, exp_neg, shift_a, mul_inv]
lemma v_shift (A : Band) (i : ℝ) : v (shift A i) = exp (-i) * v A := by
  rw [v, v, exp_neg, shift_b, mul_inv]

lemma flash_shift (A : Band) (i : ℝ) (z : ℂ) :
    flash (shift A i) z = Complex.exp (-i * z) * flash A z := by
  rw [flash,flash,u_shift,v_shift]
  unfold ph
  rw [log_mul (exp_pos _).ne' (up A).ne', log_mul (exp_pos _).ne' (vp A).ne', log_exp]
  simp only [Complex.ofReal_add, Complex.ofReal_neg, add_mul, Complex.exp_add,mul_sub]

def kernel (A B : Band) (i j : ℝ) :=
  exp (i/2) * exp (j/2) * corners (shift A i) (shift B j) (glass K)

def carrier (z : ℂ) (t : ℝ) := Complex.exp (t*(z-1/2))

lemma kernel_sum (A B : Band) (i j : ℝ) :
    HasSum (fun w : Spectrum K => toll A B w.z * carrier w.z (j-i)) (ofReal (kernel K A B i j)) := by
  rw [kernel, Complex.ofReal_mul]
  refine ((corners_sum K _ _).mul_left _).congr_fun (fun w => ?_)
  rw [toll, toll, flash_shift, flash_shift, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]

  rw [carrier, show ofReal (j-i)*(w.z-1/2) =
    ofReal (i/2) + ofReal (j/2) + (-i * w.z) + (-j * (1-w.z)) by push_cast; ring]
  simp only [Complex.exp_add]
  ac_rfl

omit [IsGalois ℚ K] in
lemma kernel_symm (A B : Band) (i j : ℝ) :
    kernel K A B i j = kernel K B A j i := by
  rw [kernel,kernel, mul_comm (exp (i/2))]
  congr 1
  generalize shift A i = X; generalize shift B j = Y
  rw [corners,corners, glass_symm K (u X) (u Y),glass_symm K (u X) (v Y),
    glass_symm K (v X) (u Y),glass_symm K (v X) (v Y)]
  cash

lemma norm_carrier (z : ℂ) (t : ℝ) :
    ‖carrier z t‖ = exp (t*(z.re-1/2)) := by
  rw [carrier,Complex.norm_exp,Complex.re_ofReal_mul]
  simp

lemma flash_ne (A : Band) {z : ℂ} (hz : 0 < z.re) : flash A z ≠ 0 := by
  rw [flash, Ne, sub_eq_zero]
  intro e
  have e' := congrArg (‖·‖) e
  rw [norm_ph,norm_ph,exp_eq_exp] at e'
  cash [log_lt_log (vp A) (vu A)]

lemma toll_ne (A B : Band) (w : Spectrum K) : toll A B w.z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero w.ne w.one_sub_ne)) (flash_ne A w.strip.1))
    (flash_ne B w.strip')

variable {D : ℝ} {A B : Band}

lemma Shelf.u_le (s : Shelf D A) : u A ≤ D := by cash [s.lo,s.large] unfold [u]

lemma Shelf.norm_flash (s : Shelf D A) {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1) :
    ‖flash A z‖ ≤ 2*D := by
  refine (norm_sub_le ..).trans ((add_le_add
    (norm_ph_bound (up A) hp hq) (norm_ph_bound (vp A) hp hq)).trans ?_)
  cash [s.u_le, s.large, vu A]

lemma norm_toll (s : Shelf D A) (r : Shelf D B) (w : Spectrum K) :
    ‖toll A B w.z‖ ≤ w.mass * (2*D)^2 := by
  have h := (reflect K w).strip
  rw [reflect_z] at h
  rw [toll,norm_mul,norm_mul,norm_coin,sq,← mul_assoc]
  have := w.mass_pos
  gcongr
  · cash [s.large]
  · exact s.norm_flash w.strip.1 w.strip.2
  · exact r.norm_flash h.1 h.2

end OAI.NumberTheory.RankCircuits.DES
