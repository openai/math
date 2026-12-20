module

public import OAI.NumberTheory.ShaAV.Inf.Eval
public import OAI.NumberTheory.ShaAV.PV.Morphisms

/-!
# Functoriality of infinitesimal points
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open MvPolynomial hiding X eval

variable {X : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S] (p : X.Inf R)
variable {Y Z : PV} {φ : X → Y} {ψ : Y → Z}

private lemma eval_poly_aff_eq {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : X) (i : X.ι) :
    P.eval (X.aff x i) = (X.coord x i)⁻¹ ^ d * X.ev P x := by
  rw [show X.aff x i = (X.coord x i)⁻¹ • X.coord x from funext fun _ => by
        rw [PV.aff, div_eq_mul_inv, mul_comm]; rfl,
    hp.eval_smul, X.ev_apply]

/-- Apply a regular map to an infinitesimal point by evaluating affine coordinates. -/
def push (h : X.Reg Y φ) : Y.Inf R where
  base := φ p.base
  coord := fun j => p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j)
  reduce j := by simp [PV.aff]
  norm := by
    rw [← p.eval_one]
    apply p.eval_congr
    have he := Y.eventually_ne_zero (x := φ p.base)
      (Y.var_mem (Y.lead (φ p.base))) (by simp [var])
    exact ((h.tendsto p.base).eventually he).mono fun x hx => div_self hx
  vanish := by
    intro d P hp hp0
    rw [← p.eval_poly (f := fun x => Y.aff (φ x) (Y.lead (φ p.base)))
      (fun j => (Y.regAt_aff (by simp) j).comp h)]
    apply p.eval_eq_zero
    exact Filter.Eventually.of_forall fun x => by
      rw [eval_poly_aff_eq hp, Y.ev_apply, hp0, mul_zero]

@[simp] lemma push_base (h : X.Reg Y φ) : (p.push h).base = φ p.base := rfl

lemma push_coord (h : X.Reg Y φ) (j : Y.ι) :
    (p.push h).coord j = p.eval (fun x => Y.aff (φ x) (Y.lead (φ p.base)) j) := rfl

lemma push_eval (h : X.Reg Y φ) {f : Y → ℂ} (hf : Y.RegAt (φ p.base) f) :
    (p.push h).eval f = p.eval (f ∘ φ) := by
  obtain ⟨d,P,Q,hp,hq,hx,he⟩ := exists_fraction hf
  apply ((p.push h).unit_aeval_coord hx).mul_left_cancel
  rw [(p.push h).mul_eval_eq hf hp hq he]
  let z (x : X) := Y.aff (φ x) (Y.lead (φ p.base))
  have hz : ∀ j, X.RegAt p.base (fun x => z x j) := fun j =>
    (Y.regAt_aff (by simp) j).comp h
  rw [show (p.push h).coord = fun j => p.eval (fun x => z x j) by rfl,
    ← p.eval_poly hz, ← p.eval_poly hz,
    ← p.eval_mul (regAt_eval_poly hz _) (hf.comp h)]
  congr 1
  funext x
  rw [Pi.mul_apply, eval_poly_aff_eq hp, eval_poly_aff_eq hq, ← he, mul_assoc]; rfl

lemma push_aff (h : X.Reg Y φ) {i : Y.ι} (hi : Y.coord (φ p.base) i ≠ 0) (j : Y.ι) :
    (p.push h).aff i j = p.eval (fun x => Y.aff (φ x) i j) := by
  rw [← (p.push h).eval_aff hi, push_eval _ _ (Y.regAt_aff hi j)]; rfl

lemma push_push (h : X.Reg Y φ) (k : Y.Reg Z ψ) :
    (p.push h).push k = p.push (k.comp h) :=
  ext fun j => p.push_eval h ((Z.regAt_aff (by simp) j).comp k)

@[simp] lemma push_id : p.push (.id X) = p :=
  ext fun j => (p.eval_aff (show X.coord p.base (X.lead p.base) ≠ 0 by simp) j).trans
    (p.aff_lead j)

@[simp] lemma push_const (y : Y) : p.push (.const X Y y) = Y.lift y :=
  ext fun j => (p.eval_const _).trans (by simp [PV.aff])

lemma push_congr {φ' : X → Y} {h : X.Reg Y φ} {h' : X.Reg Y φ'} (e : φ = φ') :
    p.push h = p.push h' := by cases e; rfl

lemma map_push (h : X.Reg Y φ) (f : R →ₐ[ℂ] S) :
    (p.map f).push h = (p.push h).map f :=
  ext fun _ => p.map_eval _ _

@[simp] lemma lift_push (x : X) (h : X.Reg Y φ) :
    (X.lift x : X.Inf R).push h = Y.lift (φ x) := by
  ext
  simp [push_coord, PV.aff]

/-- Factor converting evaluation of pulled forms into evaluation on the pushed point. -/
def factor (Y : PV) (φ : X → Y) (d : ℕ) (g : X → ℂ) : R :=
  p.form d (g * (Y.var (Y.lead (φ p.base)) ∘ φ))

@[simp] lemma res_factor (φ : X → Y) (d : ℕ) (g : X → ℂ) :
    Aug.res (p.factor Y φ d g) = g p.base := by simp [factor, var]

/-- Evaluations transform homogeneously for a presenting map. -/
lemma form_pull (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : X.Presents Y φ d g)
    {n : ℕ} {f : Y → ℂ} (hf : f ∈ Y.forms n) :
    p.form (d*n) (g ^ n * (f ∘ φ)) =
      p.factor Y φ d g ^ n * (p.push h).form n f := by
  let i := Y.lead (φ p.base)
  let l := X.lead p.base
  have hi : Y.coord (φ p.base) i ≠ 0 := by simp [i]
  have hG := regAt_form_div (hg i) (show X.coord p.base l ≠ 0 by simp [l])
  have hF := regAt_form_div hf hi
  unfold factor form
  rw [push_base, p.push_eval h hF, ← p.eval_pow hG, ← p.eval_mul (hG.pow n) (hF.comp h)]
  apply p.eval_congr
  refine ((h.tendsto p.base).eventually (Y.eventually_ne_zero (Y.var_mem i) hi)).mono ?_
  intro x hx
  change Y.coord (φ x) i ≠ 0 at hx
  change g x ^ n * f (φ x) / X.coord x l ^ (d*n) =
    (g x * Y.coord (φ x) i / X.coord x l ^ d) ^ n *
      (f (φ x) / Y.coord (φ x) i ^ n)
  rw [div_pow, mul_pow, pow_mul, div_mul_eq_mul_div, mul_assoc (g x ^ n),
    mul_div_cancel₀ _ (pow_ne_zero _ hx)]

lemma form_presents (h : X.Reg Y φ) {d : ℕ} {g : X → ℂ} (hg : X.Presents Y φ d g)
    (i : Y.ι) :
    p.form d (g * (Y.var i ∘ φ)) =
      p.factor Y φ d g * (p.push h).coord i := by
  simpa only [pow_one, Nat.mul_one, form_var] using p.form_pull h hg (Y.var_mem i)

end SAV.PV.Inf
