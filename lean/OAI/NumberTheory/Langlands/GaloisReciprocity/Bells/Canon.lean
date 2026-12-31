module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Steps

/-! # Logarithmic derivatives -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Complex
open scoped Real

/-- A genuine logarithmic derivative. -/
structure LogAt (f : ℂ → ℂ) (z r : ℂ) : Prop where
  ne : f z ≠ 0
  diff : DifferentiableAt ℂ f z
  eq : logDeriv f z = r

namespace LogAt

variable {f g : ℂ → ℂ} {z r s d : ℂ}

lemma mul (a : LogAt f z r) (b : LogAt g z s) :
    LogAt (fun w => f w * g w) z (r + s) :=
  ⟨mul_ne_zero a.ne b.ne, a.diff.mul b.diff,
    by erw [logDeriv_mul z a.ne b.ne a.diff b.diff, a.eq, b.eq]⟩

lemma comp (a : LogAt f (g z) r) (h : HasDerivAt g d z) :
    LogAt (fun w => f (g w)) z (r * d) :=
  ⟨a.ne, a.diff.comp z h.differentiableAt, by
    change logDeriv (f ∘ g) z = _
    rw [logDeriv_comp a.diff h.differentiableAt, a.eq, h.deriv]⟩

lemma translate (c : ℂ) (a : LogAt f (z + c) r) :
    LogAt (fun w => f (w+c)) z r := by
  simpa only [mul_one] using comp (g := (· + c)) a ((hasDerivAt_id' z).add_const c)

lemma const (z : ℂ) {c} (hc : c ≠ 0) : LogAt (fun _ => c) z 0 :=
  ⟨hc, differentiableAt_const c, by simp⟩

private lemma of_inverse (h : Differentiable ℂ (fun w => (f w)⁻¹)) (hz : f z ≠ 0) :
    LogAt f z (logDeriv f z) :=
  ⟨hz, by simpa using (h z).fun_inv (inv_ne_zero hz), rfl⟩

lemma gammaReal (hz : 0 < z.re) : LogAt Gammaℝ z (digammaℝ z) :=
  of_inverse differentiable_Gammaℝ_inv (Gammaℝ_ne_zero_of_re_pos hz)

lemma gamma (hz : 0 < z.re) : LogAt Gamma z (logDeriv Gamma z) :=
  of_inverse differentiable_one_div_Gamma (Gamma_ne_zero_of_re_pos hz)

private lemma damping (z : ℂ) {x : ℝ} (hx : 0 < x) :
    LogAt (fun w => (x : ℂ) ^ (-w)) z (- (Real.log x : ℂ)) := by
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  have base (t : ℂ) : LogAt exp t 1 :=
    ⟨exp_ne_zero _, differentiableAt_exp, by
      simp [logDeriv_apply]⟩
  simpa using comp (base _) ((hasDerivAt_id' z).neg.const_mul (log x))

private lemma duplication (hz : 0 < z.re) :
    digammaℝ z + digammaℝ (z+1) =
      logDeriv Gamma z - Real.log (2 * π) := by
  have a := mul (gammaReal hz)
    (translate 1 (gammaReal (z := z+1) (by simpa using add_pos hz zero_lt_one)))
  simp only [Gammaℝ_mul_Gammaℝ_add_one] at a
  have b := (const z two_ne_zero).mul (damping z (x := 2 * π) (by positivity))
  have c := (b.mul (gamma hz)).eq
  push_cast at c
  rw [← a.eq]
  exact c.trans (by ring)

end LogAt

theorem G_log {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    let z := (1/2 + b + t * I : ℂ)
    DifferentiableAt ℂ Gamma z ∧ Gamma z ≠ 0 ∧
      G b t = (logDeriv Gamma z).re - Real.log (2 * π) := by
  intro z
  have hz : 0 < z.re := by simpa [z] using add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 1/2) hb
  refine ⟨(LogAt.gamma hz).diff, (LogAt.gamma hz).ne, ?_⟩
  unfold G psi
  rw [show 1 / 2 + (b + t * I) = z by dsimp [z]; ring,
    show 1 / 2 + (b + 1 + t * I) = z + 1 by dsimp [z]; ring,
    ← add_re, LogAt.duplication hz, sub_re, ofReal_re]

open scoped ComplexConjugate

private lemma reflection {z : ℂ} (hz : z.re = 1/2) :
    (digammaℝ (1-z)).re < (digammaℝ (1+z)).re := by
  have h₁ := LogAt.comp (LogAt.gammaReal (z := 1-z) (by simp [hz]; norm_num))
    ((hasDerivAt_id' z).const_sub 1)
  have h₂ := LogAt.comp (LogAt.gammaReal (z := 1+z) (by simp [hz]; norm_num))
    ((hasDerivAt_id' z).const_add 1)
  have h := h₁.mul h₂
  simp only [Gammaℝ_one_sub_mul_Gammaℝ_one_add, mul_one, mul_neg] at h
  let w := (π : ℂ) * z/2
  have hc : cos w ≠ 0 := by simpa [w] using h.ne
  have cf : 0 < (sin w / cos w).re := by
    have hw : 2*w.re = π/2 := by simp [w, hz]; ring
    have hh := sin_add w (conj w)
    rw [add_conj, hw, ← ofReal_sin, Real.sin_pi_div_two, cos_conj, sin_conj] at hh
    apply_fun re at hh
    simp only [add_re, mul_re, conj_re, conj_im, ofReal_re] at hh
    rw [div_re, ← add_div]
    exact div_pos (by linarith) (normSq_pos.mpr hc)
  let dc := (((hasDerivAt_id' z).const_mul (π : ℂ)).div_const 2).ccos
  have eq := logDeriv_comp (f := (·⁻¹)) (g := fun x => cos (π * x/2))
    (differentiableAt_id.inv hc) dc.differentiableAt
  rw [logDeriv_inv, dc.deriv] at eq
  have e : -digammaℝ (1-z) + digammaℝ (1+z) = sin w / cos w * (π / 2 : ℂ) :=
    h.eq.symm.trans <| eq.trans (by dsimp [w]; ring)
  rw [← sub_pos, sub_eq_neg_add, ← neg_re, ← add_re, e, mul_re]
  simpa using mul_pos cf (half_pos Real.pi_pos)

lemma correction_nonneg_of (t : ℝ)
    (sym : psi (-(t * I)) = psi (t * I)) : 0 ≤ correction t := by
  unfold correction
  refine div_nonneg (sub_nonneg.mpr ?_) zero_le_two
  rw [← sym]
  unfold psi
  have h := reflection (z := 1/2+t * I) (by simp)
  ring_nf at h ⊢
  exact h.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

