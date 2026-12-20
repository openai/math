module

public import OAI.NumberTheory.ShaAV.Inf.Fraction
public import OAI.NumberTheory.ShaAV.PV.Regular

/-!
# Evaluation on infinitesimal points: local API

Evaluation depends only on the germ and is compatible with regular arithmetic operations.
One can compute evaluation in any affine chart meeting the infinitesimal point, reducing to
plain polynomial evaluation in affine coordinates. Conversely one can construct the point
by giving its affine coordinates in that chart.

-/

@[expose] public section
noncomputable section

namespace SAV.PV

open MvPolynomial hiding X eval
open Filter

namespace Inf

lemma aeval_homogeneous_smul {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d) (c : S) (u : ι → S) :
    aeval (c • u) P = c ^ d * aeval u P := by
  have e := (h.map (algebraMap R S)).eval_smul c u
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at e
  exact e

variable {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : X.Inf R) {f g : X → ℂ}

lemma eval_neg (hf : X.RegAt p.base f) : p.eval (-f) = -p.eval f :=
  eq_neg_of_add_eq_zero_left (by rw [← p.eval_add hf.neg hf, neg_add_cancel, eval_zero])

lemma eval_sub (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f - g) = p.eval f - p.eval g := by
  rw [sub_eq_add_neg, p.eval_add hf hg.neg, p.eval_neg hg, sub_eq_add_neg]

lemma eval_eq_zero (he : ∀ᶠ x in X.nhds p.base, f x = 0) : p.eval f = 0 := by
  obtain ⟨d,g,hg,hx,hy⟩ := X.mem_nhds.mp he
  obtain ⟨Q,hq,rfl⟩ := X.mem_forms.mp hg
  rw [p.eval_eq (isHomogeneous_zero ..) hq hx, map_zero, zero_mul]
  rw [map_zero]
  funext x
  by_cases h : X.ev Q x = 0
  · simp [h]
  · have hy' : f x = 0 := hy h
    simp [hy']

lemma eval_congr (he : f =ᶠ[X.nhds p.base] g) : p.eval f = p.eval g := by
  by_cases hf : X.RegAt p.base f
  · rw [← sub_eq_zero, ← p.eval_sub hf (hf.congr he)]
    exact p.eval_eq_zero (he.mono fun x hx => sub_eq_zero.mpr hx)
  · have hg : ¬X.RegAt p.base g := fun hg => hf (hg.congr he.symm)
    letI := X.top
    rw [p.eval_of_not_regAt hf, p.eval_of_not_regAt hg, he.eq_of_nhds]

lemma eval_inv (hf : X.RegAt p.base f) (hx : f p.base ≠ 0) :
    p.eval (f⁻¹) = Ring.inverse (p.eval f) := by
  apply (p.unit_eval.mpr hx).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (p.unit_eval.mpr hx),
    ← p.eval_mul hf (hf.inv hx), ← p.eval_one]
  exact p.eval_congr ((hf.eventually_ne hx).mono fun x h => mul_inv_cancel₀ h)

lemma eval_div (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.eval f * Ring.inverse (p.eval g) := by
  rw [div_eq_mul_inv, p.eval_mul hf (hg.inv hx), p.eval_inv hg hx]

lemma eval_pow (hf : X.RegAt p.base f) (n : ℕ) :
    p.eval (f ^ n) = p.eval f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, p.eval_mul (hf.pow n) hf, ih, pow_succ]

lemma eval_smul (c : ℂ) (hf : X.RegAt p.base f) :
    p.eval (c • f) = c • p.eval f := by
  change p.eval ((fun _ => c) * f) = _
  rw [p.eval_mul (.const c) hf, eval_const, Algebra.smul_def]

lemma eval_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, X.RegAt p.base (f i)) :
    p.eval (∑ i ∈ s, f i) = ∑ i ∈ s, p.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, X.RegAt p.base (f j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.eval_add (hf i (Finset.mem_insert_self ..)) (.sum h), ih h]

lemma regAt_eval_poly {ι : Type*} {x : X} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt x (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    X.RegAt x (fun x => P.eval (f x)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact .const _
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact hp.mul (hf _)

lemma eval_poly {ι : Type*} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt p.base (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    p.eval (fun x => P.eval (f x)) =
      aeval (fun i => p.eval (fun x => f x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq =>
    simp only [map_add]
    rw [p.eval_add_apply (regAt_eval_poly hf _) (regAt_eval_poly hf _), hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, eval_X, aeval_X]
    rw [p.eval_mul_apply (regAt_eval_poly hf _) (hf _), hp]

@[simp] lemma res_aff (i j : X.ι) : Aug.res (p.aff i j) = X.aff p.base i j := by
  simp [aff, PV.aff, div_eq_mul_inv]

lemma aff_mul_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.aff i j * p.coord i = p.coord j :=
  Ring.inverse_mul_cancel_right _ _ (p.unit_coord hi)

lemma aff_self {i : X.ι} (hi : X.coord p.base i ≠ 0) : p.aff i i = 1 :=
  Ring.mul_inverse_cancel _ (p.unit_coord hi)

lemma eval_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.eval (fun x => X.aff x i j) = p.aff i j := by
  change p.eval (X.var j / X.var i) = _
  rw [p.eval_ratio (X.var_mem _) (X.var_mem _) hi, p.form_var, p.form_var]
  rfl

lemma eval_poly_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (P : MvPolynomial X.ι ℂ) :
    p.eval (fun x => P.eval (X.aff x i)) = aeval (p.aff i) P := by
  rw [p.eval_poly (f := fun x => X.aff x i) (fun j => X.regAt_aff hi j)]
  rw [show (fun j => p.eval (fun x => X.aff x i j)) = p.aff i from
    funext (p.eval_aff hi)]

lemma aeval_aff {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (i : X.ι) :
    aeval (p.aff i) P = Ring.inverse (p.coord i)^d * aeval p.coord P := by
  rw [show p.aff i = Ring.inverse (p.coord i) • p.coord from
    funext fun _ => mul_comm _ _, aeval_homogeneous_smul hp]

lemma form_ratio {d : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) * p.form d g = p.form d f := by
  rw [p.eval_ratio hf hg hx, Ring.inverse_mul_cancel_right _ _ (p.unit_form.mpr hx)]

lemma form_congr (d : ℕ) (he : f =ᶠ[X.nhds p.base] g) :
    p.form d f = p.form d g :=
  p.eval_congr (he.mono fun _ hx => congrArg (· / _) hx)

lemma form_local {i : X.ι} (hi : X.coord p.base i ≠ 0) {d : ℕ}
    (hf : X.RegAt p.base (fun x => f x / X.coord x i ^ d)) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f := by
  let l := X.lead p.base
  have hl : X.coord p.base l ≠ 0 := by simp [l]
  have he : p.eval (fun x => X.aff x l i) = p.coord i :=
    (p.eval_aff hl i).trans (p.aff_lead i)
  rw [← he, ← p.eval_pow (X.regAt_aff hl i),
    ← p.eval_mul hf ((X.regAt_aff hl i).pow d)]
  apply p.eval_congr
  refine (X.eventually_ne_zero (X.var_mem i) hi).mono fun x hx => ?_
  change f x / X.coord x i ^ d * X.aff x l i ^ d = _
  rw [PV.aff, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d hx)]

lemma regAt_form_div {x : X} {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord x i ≠ 0) : X.RegAt x (fun y => f y / X.coord y i ^ d) := by
  have hg : X.var i ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem i) d
  exact X.regAt_div hf hg (pow_ne_zero _ hi)

lemma form_coord {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f :=
  p.form_local hi (regAt_form_div hf hi)

lemma coord_via_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.coord j = p.aff i j * Ring.inverse (p.aff i (X.lead p.base)) := by
  change _ = _ * Ring.inverse (p.coord (X.lead p.base) * Ring.inverse (p.coord i))
  rw [p.norm, one_mul, Ring.inverse_inverse (p.unit_coord hi),
    p.aff_mul_coord hi]

lemma ext_aff {q : X.Inf R} (hb : p.base = q.base) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) (he : p.aff i = q.aff i) : p = q :=
  ext fun j => by
    rw [p.coord_via_aff hi, q.coord_via_aff (hb ▸ hi), he, hb]

end Inf

/-- Construct an infinitesimal point using any chart meeting `x`. -/
lemma exists_inf_aff (X : PV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (x : X) {i : X.ι} (hi : X.coord x i ≠ 0) (z : X.ι → R)
    (zi : z i = 1) (red : ∀ j, Aug.res (z j) = X.aff x i j)
    (vanish : ∀ {d : ℕ} {P : MvPolynomial X.ι ℂ}, P.IsHomogeneous d →
      (∀ y, P.eval (X.coord y) = 0) → aeval z P = 0) :
    ∃ p : X.Inf R, p.base = x ∧ p.aff i = z := by
  have hz : Aug.res (z (X.lead x)) = (X.coord x i)⁻¹ := by
    rw [red, aff, X.coord_lead, one_div]
  have hu : IsUnit (z (X.lead x)) := Aug.unit (by simpa only [hz] using inv_ne_zero hi)
  let p : X.Inf R :=
    { base := x
      coord := Ring.inverse (z (X.lead x)) • z
      reduce := by
        intro j
        rw [Pi.smul_apply, smul_eq_mul, map_mul, Aug.res_inverse, hz, inv_inv, red, aff,
          mul_div_cancel₀ _ hi]
      norm := Ring.inverse_mul_cancel _ hu
      vanish := fun hp h => by rw [Inf.aeval_homogeneous_smul hp, vanish hp h, mul_zero] }
  refine ⟨p,rfl,funext fun j => ?_⟩
  apply (p.unit_coord hi).mul_right_cancel
  rw [p.aff_mul_coord hi j]
  change _ * z j = z j * (_ * z i)
  rw [zi, mul_one, mul_comm]

end SAV.PV
