module

public import OAI.NumberTheory.Langlands.Price.Vertical
public import OAI.NumberTheory.Langlands.Price.Touch

/-!
# Encoding local pivot inequality by a disk
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price.Pivot

open Complex (I)

variable {C : TriCat.{0}} {P : ℂ → Price C}
  {J j : ℝ} {z v : ℂ}

private lemma slope {E b K : ℝ} (kp : 0 < K) (small : |b| ≤ K/4)
    (test : ∀ h : ℝ, |h| ≤ 1/4 → 0 ≤ E + 2*h*b + K*h^2) :
    b^2 ≤ K*E := by
  have m := test (-b/K) (by rw [abs_div,abs_neg,abs_of_pos kp,div_le_iff₀ kp]; linarith)
  field_simp at m
  linarith

private lemma energy {t : ℂ} {K : ℝ} (zn : ‖z‖ ≤ 1) (y : 1/8 ≤ z.im)
    (e : 0 ≤ (z*t).im) (small : (z*t).im ≤ K)
    (im : t.im^2 ≤ K * (z*t).im) :
    ‖z*t‖^2 ≤ 256*K*(z*t).im := by
  have i : (z.im:ℂ)*t = (z*t).im - (starRingEnd ℂ z)*t.im := by
    apply Complex.ext <;> simp
  have v := norm_sub_le ((z*t).im:ℂ) ((starRingEnd ℂ z)*t.im)

  rw [← i,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ z.im),
    Complex.norm_real, Real.norm_of_nonneg e, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs] at v
  have u : ‖z*t‖ ≤ 8*((z*t).im + |t.im|) := by
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_right y (norm_nonneg t),v,
      mul_le_mul_of_nonneg_right zn (abs_nonneg t.im),mul_le_mul_of_nonneg_right zn (norm_nonneg t)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) u 2, im, sq_abs t.im,
    sq_nonneg ((z*t).im - |t.im|), mul_le_mul_of_nonneg_right small e]

@[expose] public def amplifier (J : ℝ) := 256 * (40 * (J+1))

private lemma energy_bound (h : Vertical P J) (p : Pivot P 1 j) (nj : 0 ≤ j)
    (d : j ≤ J) (zn : ‖z‖ ≤ 3/4) (y : 1/8 ≤ z.im)
    (hv : v ∈ velocities P z) :
    ‖z*(j-z*v)‖^2 ≤ amplifier J * (z*(j-z*v)).im := by
  have zp : 0 < z.im := by linarith
  have z1 : ‖z‖ ≤ 1 := by linarith
  have j0 := h.nonneg
  have vn : ‖v‖ ≤ 8*J :=
    (h.speed zp v hv).trans ((div_le_iff₀ zp).mpr (by nlinarith))
  let K := 40 * (J+1)
  have kp : 0 < K := by unfold K; positivity
  let t := j-z*v

  have tn : ‖t‖ ≤ K/4 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg nj]
    unfold K
    linarith [mul_le_mul_of_nonneg_right z1 (norm_nonneg v)]
  have test (a : ℝ) (s : |a| ≤ 1/4) :
      0 ≤ (z*t).im + 2*a*t.im + K*a^2 := by
    have l := p zp (z+a) (by simp) ((norm_add_le ..).trans
      (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)) v hv
    have va : 0 ≤ v.im + K := by
      unfold K
      linarith [(abs_le.mp (Complex.abs_im_le_norm v)).1]
    unfold t
    simp [sq] at l ⊢
    linarith only [l,mul_nonneg va (sq_nonneg a)]
  apply energy (t := t) z1 y
  · simpa using test 0 (by norm_num)
  · exact (Complex.im_le_norm _).trans (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg t) z1).trans (tn.trans (by linarith)))
  · exact slope kp ((Complex.abs_im_le_norm _).trans tn) test

private lemma disk_scalar {g : ℂ} {K : ℝ} (kp : 0 < K)
    (h : ‖g‖^2 ≤ K * g.im) :
    ‖1 + (I/K)*g‖ ≤ 1 := by
  have e : 0 ≤ K * g.im := (sq_nonneg _).trans h
  have kn := Complex.ofReal_ne_zero.mpr kp.ne'
  rw [div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ kn, norm_div, Complex.norm_real,
    Real.norm_of_nonneg kp.le, div_le_one kp]
  apply le_of_sq_le_sq _ kp.le
  rw [Complex.sq_norm,Complex.normSq_apply] at *
  simp
  linarith

@[expose] public def tint (P : ℂ → Price C) (J j : ℝ) (z : ℂ) (X : C) : ℂ :=
  (P z).Z X + (I / amplifier J) * (z*(j * (P z).Z X - z * jet P z X))

private lemma decomp :
    tint P J j z = fun X =>
      (1 + I/amplifier J*z*j)*(P z).Z X + (-(I/amplifier J*z^2))*jet P z X := by
  funext X; unfold tint; ring

public lemma tint_bound (g : Germ P z) (B : ℝ) :
    (∀ X, ‖tint P J j z X‖ ≤ B * (P z).mass X) ↔
      ∀ v ∈ velocities P z, ‖1 + (I/amplifier J) * (z*(j-z*v))‖ ≤ B := by
  rw [decomp, g.disk]
  ring_nf

public lemma amp_one (n : 0 ≤ J) : 1 ≤ amplifier J := by unfold amplifier; linarith

public lemma drive (h : Vertical P J) (p : Pivot P 1 j) (nj : 0 ≤ j)
    (d : j ≤ J) (zn : ‖z‖ ≤ 3/4) (y : 1/8 ≤ z.im) :
    Driven P z (128 * amplifier J) (tint P J j z) := by
  let K := amplifier J
  have kp : 0 < K := zero_lt_one.trans_le (amp_one h.nonneg)
  have kn := Complex.ofReal_ne_zero.mpr kp.ne'
  have g := h.germ (z := z) (by linarith)
  refine ⟨g, by rw [decomp]; exact (g.bddCombo ..).charge, ?_, ?_⟩
  · simpa using (tint_bound g 1).mpr (fun v hv =>
      disk_scalar kp (energy_bound h p nj d zn y hv))
  let b := I * K / z^2
  have z8 := y.trans (Complex.im_le_norm z)
  have zp : 0 < ‖z‖ := by linarith
  have bn : ‖b‖ ≤ 64*K := by
    unfold b
    rw [norm_div,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg kp.le,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) z8 2) kp.le]
  refine ⟨(j:ℂ)/z - b, b, ?_, bn.trans (by change _ ≤ 128*K; linarith), ?_⟩

  · have jn : ‖(j:ℂ)/z‖ ≤ 8*j := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg nj,div_le_iff₀ zp]
      nlinarith only [z8,nj]
    refine (norm_sub_le ..).trans ((add_le_add jn bn).trans ?_)
    unfold K amplifier; linarith [h.nonneg]
  · funext X
    unfold b tint
    have nz := norm_pos_iff.mp zp
    unfold K at *
    field_simp
    linear_combination -z * (j * (P z).Z X - z * jet P z X) * Complex.I_sq

end OAI.NumberTheory.Langlands.Price.Pivot
