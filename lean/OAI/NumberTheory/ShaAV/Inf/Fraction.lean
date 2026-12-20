module

public import OAI.NumberTheory.ShaAV.Inf.Basic

/-!
# Homogeneous fractions on infinitesimal points

Evaluation rules with polynomial input only. The key point is that identities between
homogeneous polynomials on closed points transfer to the infinitesimal point, even if
its ring of values is not reduced. In particular any homogeneous representation of a
regular function gives a true identity after evaluation; one doesn't need to verify
regularity of a chosen rational expression along the infinitesimal.

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open MvPolynomial hiding X eval

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : X.Inf R)
variable {d : ℕ} {P Q : MvPolynomial X.ι ℂ} {f g : X → ℂ}

/-- Homogeneous identities transfer. -/
lemma aeval_coord_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev P = X.ev Q) : aeval p.coord P = aeval p.coord Q := by
  rw [← sub_eq_zero, ← map_sub]
  exact p.vanish (hp.sub hq) (fun x => by
    rw [map_sub, sub_eq_zero]
    have h' : aeval (X.coord x) P = aeval (X.coord x) Q := congrFun h x
    simpa using h')

lemma res_aeval_coord (Q : MvPolynomial X.ι ℂ) :
    Aug.res (aeval p.coord Q) = X.ev Q p.base := by
  rw [comp_aeval_apply]
  simp only [reduce]
  rfl

lemma unit_aeval_coord (h : X.ev Q p.base ≠ 0) : IsUnit (aeval p.coord Q) :=
  Aug.unit (by rwa [res_aeval_coord])

private lemma mem_forms_aux : f ∈ X.forms d ↔
    ∃ P : MvPolynomial X.ι ℂ, P.IsHomogeneous d ∧ X.ev P = f := Iff.rfl

lemma regAt_iff_exists_fraction {x : X} :
    X.RegAt x f ↔ ∃ pq, IsFraction X x f pq := by
  simp only [RegAt, mem_forms_aux]
  constructor
  · rintro ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he⟩
    exact ⟨(P, Q), ⟨d, hp, hq⟩, hx, he.symm⟩
  · rintro ⟨⟨P, Q⟩, ⟨d, hp, hq⟩, hx, he⟩
    exact ⟨d, _, ⟨Q, hq, rfl⟩, hx, P, hp, he.symm⟩

lemma exists_fraction {x : X} (hf : X.RegAt x f) :
    ∃ (d : ℕ) (P Q : MvPolynomial X.ι ℂ),
      P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ X.ev Q x ≠ 0 ∧ X.ev Q * f = X.ev P := by
  obtain ⟨⟨P,Q⟩, ⟨d, hp, hq⟩, hx, h⟩ := regAt_iff_exists_fraction.mp hf
  exact ⟨d, P, Q, hp, hq, hx, h⟩

/-- Cross-multiplied identities with any denominator, even vanishing. -/
lemma mul_eval_eq (hf : X.RegAt p.base f)
    (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P := by
  rw [eval, dif_pos (regAt_iff_exists_fraction.mp hf)]
  generalize he : (regAt_iff_exists_fraction.mp hf).choose = r
  rcases r with ⟨A,B⟩
  have h' := (regAt_iff_exists_fraction.mp hf).choose_spec
  rw [he] at h'
  change (∃ e, A.IsHomogeneous e ∧ B.IsHomogeneous e) ∧
    X.ev B p.base ≠ 0 ∧ X.ev B * f = X.ev A at h'
  rcases h' with ⟨⟨e, ha, hb⟩, hx, h'⟩
  have hab := p.aeval_coord_eq (hq.mul ha) (hp.mul hb) (by
    rw [map_mul, map_mul, ← h, ← h']
    ac_rfl)
  rw [map_mul, map_mul] at hab
  change _ * (aeval p.coord A * Ring.inverse (aeval p.coord B)) = _
  rw [← mul_assoc, hab, Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

lemma mul_eval_eq' (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    aeval p.coord Q * p.eval f = aeval p.coord P :=
  p.mul_eval_eq (regAt_iff_exists_fraction.mpr ⟨(P,Q), ⟨d,hp,hq⟩, hx, h⟩) hp hq h

lemma eval_eq (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) (h : X.ev Q * f = X.ev P) :
    p.eval f = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  rw [← p.mul_eval_eq' hp hq hx h, mul_comm _ (p.eval f),
    Ring.mul_inverse_cancel_right _ _ (p.unit_aeval_coord hx)]

lemma eval_of_not_regAt (hf : ¬X.RegAt p.base f) :
    p.eval f = algebraMap ℂ R (f p.base) := by
  rw [eval, dif_neg (mt regAt_iff_exists_fraction.mpr hf)]

@[simp] lemma res_eval (f : X → ℂ) : Aug.res (p.eval f) = f p.base := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,h⟩ := exists_fraction hf
    apply mul_left_cancel₀ hx
    calc
      _ = Aug.res (aeval p.coord Q * p.eval f) := by rw [map_mul, res_aeval_coord]
      _ = _ := by rw [p.mul_eval_eq hf hp hq h, res_aeval_coord, ← h]; rfl
  · simp [eval_of_not_regAt _ hf]

@[simp] lemma unit_eval : IsUnit (p.eval f) ↔ f p.base ≠ 0 := by
  rw [Aug.isUnit_iff, res_eval]

@[simp] lemma map_eval (h : R →ₐ[ℂ] S) (f : X → ℂ) :
    (p.map h).eval f = h (p.eval f) := by
  by_cases hf : X.RegAt p.base f
  · obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
    rw [(p.map h).eval_eq hp hq hx he, p.eval_eq hp hq hx he, map_mul,
      Aug.map_inverse, comp_aeval_apply, comp_aeval_apply]
    rfl
  · rw [(p.map h).eval_of_not_regAt hf, p.eval_of_not_regAt hf, map_base, h.commutes]

@[simp] lemma lift_eval (x : X) (f : X → ℂ) :
    (X.lift x : X.Inf R).eval f = algebraMap ℂ R (f x) := by
  rw [lift, map_eval]
  have he : (X.liftComplex x).eval f = f x := (X.liftComplex x).res_eval f
  rw [he]
  rfl

private lemma lead_aux (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

@[simp] lemma res_form (d : ℕ) (f : X → ℂ) : Aug.res (p.form d f) = f p.base := by
  simp [form, lead_aux]

@[simp] lemma unit_form : IsUnit (p.form d f) ↔ f p.base ≠ 0 := by
  rw [Aug.isUnit_iff, res_form]

@[simp] lemma map_form (h : R →ₐ[ℂ] S) (d : ℕ) (f : X → ℂ) :
    (p.map h).form d f = h (p.form d f) := by
  simp [form]

@[simp] lemma lift_form (x : X) (d : ℕ) (f : X → ℂ) :
    (X.lift x : X.Inf R).form d f = algebraMap ℂ R (f x) := by
  simp [form, lead_aux]

@[simp] lemma eval_const (c : ℂ) :
    p.eval (fun _ => c) = algebraMap ℂ R c := by
  have he := p.eval_eq (f := fun _ => c) (isHomogeneous_C _ c)
    (isHomogeneous_one _ _) (by simp) (by
      rw [map_one, one_mul]
      funext x
      change c = aeval (X.coord x) _
      simp)
  simpa using he

@[simp] lemma eval_zero : p.eval 0 = 0 := (p.eval_const 0).trans (map_zero _)
@[simp] lemma eval_one : p.eval 1 = 1 := (p.eval_const 1).trans (map_one _)

lemma eval_add (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f + g) = p.eval f + p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq' ((hp.mul hb).add (hq.mul ha)) (hq.mul hb) hu (by
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_add, map_mul, map_mul, map_mul, ← p.mul_eval_eq hf hp hq h,
    ← p.mul_eval_eq hg ha hb h']
  ring

lemma eval_mul (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f * g) = p.eval f * p.eval g := by
  obtain ⟨d,P,Q,hp,hq,hq',h⟩ := exists_fraction hf
  obtain ⟨e,A,B,ha,hb,hb',h'⟩ := exists_fraction hg
  have hu : X.ev (Q * B) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hq' hb'
  apply (p.unit_aeval_coord hu).mul_left_cancel
  rw [p.mul_eval_eq' (hp.mul ha) (hq.mul hb) hu (by
    rw [map_mul, map_mul, ← h, ← h']; ring)]
  rw [map_mul, map_mul, ← p.mul_eval_eq hf hp hq h,
    ← p.mul_eval_eq hg ha hb h']
  ring

lemma eval_mul_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x * g x) = p.eval f * p.eval g := p.eval_mul hf hg

lemma eval_add_apply (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (fun x => f x + g x) = p.eval f + p.eval g := p.eval_add hf hg

lemma eval_polynomial_ratio (hp : P.IsHomogeneous d) (hq : Q.IsHomogeneous d)
    (hx : X.ev Q p.base ≠ 0) :
    p.eval (X.ev P / X.ev Q) = aeval p.coord P * Ring.inverse (aeval p.coord Q) := by
  apply ((p.unit_aeval_coord hx).mul (p.unit_aeval_coord hx)).mul_left_cancel
  rw [← map_mul]

  have hu : X.ev (Q * Q) p.base ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hx hx
  rw [p.mul_eval_eq' (hq.mul hp) (hq.mul hq) hu (by
    rw [map_mul,map_mul]
    funext x
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h : X.ev Q x = 0
    · simp [h]
    · rw [mul_assoc, mul_div_cancel₀ _ h])]
  rw [map_mul, map_mul, mul_assoc, mul_comm _ (Ring.inverse _),
    Ring.mul_inverse_cancel_left _ _ (p.unit_aeval_coord hx)]

lemma form_ev (hp : P.IsHomogeneous d) : p.form d (X.ev P) = aeval p.coord P := by
  let Q : MvPolynomial X.ι ℂ := MvPolynomial.X (X.lead p.base) ^ d
  have hq : Q.IsHomogeneous d := by
    simpa using (isHomogeneous_X (R := ℂ) (X.lead p.base)).pow d
  have he (x : X) : X.ev Q x = X.coord x (X.lead p.base) ^ d := by
    change aeval (X.coord x) Q = _
    simp [Q]
  have hu : X.ev Q p.base ≠ 0 := by simp [he, lead_aux]
  have hn : aeval p.coord Q = 1 := by simp [Q]
  rw [form, show (fun x => X.ev P x / X.coord x (X.lead p.base) ^ d) = X.ev P / X.ev Q from
    funext fun x => by rw [Pi.div_apply, he], p.eval_polynomial_ratio hp hq hu, hn]
  simp

lemma eval_ratio (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.form d f * Ring.inverse (p.form d g) := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [p.eval_polynomial_ratio hp hq hx, p.form_ev hp, p.form_ev hq]

@[simp] lemma form_zero (d : ℕ) : p.form d 0 = 0 := by
  rw [← map_zero X.ev, p.form_ev (isHomogeneous_zero ..), map_zero]

@[simp] lemma form_deg_zero (f : X → ℂ) : p.form 0 f = p.eval f := by
  simp [form]

lemma form_add (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f + g) = p.form d f + p.form d g := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [← map_add, p.form_ev (hp.add hq), p.form_ev hp, p.form_ev hq, map_add]

lemma form_smul (c : ℂ) (hf : f ∈ X.forms d) :
    p.form d (c • f) = c • p.form d f := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  rw [← map_smul, p.form_ev _, p.form_ev hp, map_smul]
  exact (homogeneousSubmodule X.ι ℂ d).smul_mem c hp

/-- Evaluation on the form space as a linear map. -/
def formLinear (d : ℕ) : X.forms d →ₗ[ℂ] R where
  toFun f := p.form d f
  map_add' f g := p.form_add f.property g.property
  map_smul' c f := p.form_smul c f.property

@[simp] lemma formLinear_apply (f : X.forms d) : p.formLinear d f = p.form d f := rfl

lemma form_sub (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) :
    p.form d (f - g) = p.form d f - p.form d g :=
  map_sub (p.formLinear d) ⟨_,hf⟩ ⟨_,hg⟩

lemma form_neg (hf : f ∈ X.forms d) :
    p.form d (-f) = -p.form d f :=
  map_neg (p.formLinear d) ⟨_,hf⟩

lemma form_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, f i ∈ X.forms d) :
    p.form d (∑ i ∈ s, f i) = ∑ i ∈ s, p.form d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf₁ := hf i (Finset.mem_insert_self ..)
    have hf₂ : ∀ j ∈ s, f j ∈ X.forms d :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      p.form_add hf₁ (Submodule.sum_mem _ hf₂), ih hf₂]

lemma form_mul {e : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    p.form (d+e) (f * g) = p.form d f * p.form e g := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  obtain ⟨Q,hq,rfl⟩ := mem_forms_aux.mp hg
  rw [← map_mul, p.form_ev (hp.mul hq), p.form_ev hp, p.form_ev hq, map_mul]

lemma form_pow (hf : f ∈ X.forms d) (n : ℕ) :
    p.form (n*d) (f^n) = p.form d f ^ n := by
  obtain ⟨P,hp,rfl⟩ := mem_forms_aux.mp hf
  rw [← map_pow, p.form_ev _, p.form_ev hp, map_pow]
  simpa [Nat.mul_comm] using hp.pow n

@[simp] lemma form_var (i : X.ι) : p.form 1 (X.var i) = p.coord i := by
  have h : X.var i = X.ev (MvPolynomial.X i) :=
    funext fun x => (aeval_X (X.coord x) i).symm
  rw [h, p.form_ev (isHomogeneous_X ℂ i), aeval_X]

end SAV.PV.Inf
