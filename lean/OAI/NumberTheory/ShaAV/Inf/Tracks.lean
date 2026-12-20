module

public import OAI.NumberTheory.ShaAV.Inf.Product
public import OAI.NumberTheory.ShaAV.PV.Biforms

/-!
# Presentations as maps on infinitesimal cones

`Tracks` expresses a commutative square consisting of an input infinitesimal point,
an output infinitesimal point, a factor of automorphy, and a presentation of a
regular map. The calculus of these helps lift identities among scalar factors
to infinitesimal identities.

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

variable {X Y Z : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma pair_eval_fst (p : X.Inf R) (q : Y.Inf R) {f : X → ℂ} (hf : X.RegAt p.base f) :
    (p.pair q).eval (f ∘ Prod.fst) = p.eval f := by
  rw [← (p.pair q).push_eval (X.reg_fst Y) hf, ← fst, pair_fst]

lemma pair_eval_snd (p : X.Inf R) (q : Y.Inf R) {f : Y → ℂ} (hf : Y.RegAt q.base f) :
    (p.pair q).eval (f ∘ Prod.snd) = q.eval f := by
  rw [← (p.pair q).push_eval (X.reg_snd Y) hf, ← snd, pair_snd]

lemma form_prod (p : X.Inf R) (q : Y.Inf R) {f : X → ℂ} {g : Y → ℂ} {d : ℕ}
    (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (p.pair q).form d (fun z => f z.1 * g z.2) = p.form d f * q.form d g := by
  have h := regAt_form_div hf
    (show X.coord p.base (X.lead p.base) ≠ 0 from by simp)
  have k := regAt_form_div hg
    (show Y.coord q.base (Y.lead q.base) ≠ 0 from by simp)
  unfold form
  rw [← pair_eval_fst p q h, ← pair_eval_snd p q k,
    ← (p.pair q).eval_mul (h.comp (X.reg_fst Y)) (k.comp (X.reg_snd Y))]
  congr 1
  funext z
  rw [pair_base, X.prod_lead Y]
  change f z.1 * g z.2 / (_ * _) ^ d = _
  rw [mul_pow]
  exact (div_mul_div_comm _ _ _ _).symm

/-- The projective presentation sends this infinitesimal input to this
infinitesimal output with the indicated scalar factor. -/
structure Tracks (p : X.Inf R) (q : Y.Inf R) (a : R) (φ : X → Y) (d : ℕ)
    (f : X → ℂ) : Prop where
  reg : X.Reg Y φ
  pres : X.Presents Y φ d f
  push : p.push reg = q
  factor : p.factor Y φ d f = a

namespace Tracks

variable {p : X.Inf R} {q : Y.Inf R} {r : Z.Inf R}
  {a b : R} {φ : X → Y} {d e : ℕ} {f : X → ℂ}

lemma eq {q' : Y.Inf R} {φ' : X → Y} {f' : X → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks p q' b φ' e f')
    (maps : ∀ x, φ x = φ' x) (deg : d = e) (fac : ∀ x, f x = f' x) : a = b := by
  rw [← h.factor, ← k.factor, funext maps, deg, funext fac]

lemma form (h : Tracks p q a φ d f) (i : Y.ι) :
    p.form d (f * (Y.var i ∘ φ)) = a * q.coord i := by
  rw [p.form_presents h.reg h.pres, h.factor, h.push]

lemma pull (h : Tracks p q a φ d f) {g : Y → ℂ} (hg : g ∈ Y.forms e) :
    p.form (d*e) (f ^ e * (g ∘ φ)) = a ^ e * q.form e g := by
  rw [p.form_pull h.reg h.pres hg, h.factor, h.push]

lemma id (p : X.Inf R) : Tracks p p 1 id 1 1 :=
  ⟨.id _, fun i => by rw [one_mul]; exact X.var_mem i,
    p.push_id, by simp [Inf.factor, norm]⟩

lemma const (p : X.Inf R) (y : Y) : Tracks p (Y.lift y) 1 (fun _ => y) 0 1 :=
  ⟨.const _ _ _, fun _ => by rw [one_mul]; exact X.const_mem _,
    p.push_const _, by simp [Inf.factor, var, Function.comp_def]⟩

lemma comp {ψ : Y → Z} {g : Y → ℂ}
    (k : Tracks q r b ψ e g) (h : Tracks p q a φ d f) :
    Tracks p r (a ^ e * b) (ψ ∘ φ) (d*e) (f ^ e * (g ∘ φ)) := by
  refine ⟨k.reg.comp h.reg, ?_, ?_, ?_⟩
  · intro i
    rw [mul_assoc]
    exact h.pres.pull (k.pres i)
  · rw [← push_push _ h.reg k.reg, h.push, k.push]
  · have e' : q.base = φ p.base := by rw [← h.push]; rfl
    rw [← k.factor, Inf.factor, Inf.factor, mul_assoc, e']
    exact h.pull (k.pres _)

lemma pair {ψ : X → Z} {g : X → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks p r b ψ e g) :
    Tracks p (q.pair r) (a * b) (fun x => (φ x, ψ x)) (d+e) (f * g) := by
  refine ⟨h.reg.pair k.reg, ?_, ?_, ?_⟩
  · intro ij
    change f * g * ((Y.var (ofLex ij).1 ∘ φ) * (Z.var (ofLex ij).2 ∘ ψ)) ∈ _
    rw [mul_mul_mul_comm]
    exact X.mul_mem (h.pres _) (k.pres _)
  · rw [push_pair _ h.reg k.reg, h.push, k.push]
  · rw [← h.factor, ← k.factor, Inf.factor, prod_lead]
    change p.form (d+e) (f * g * ((Y.var (Y.lead (φ p.base)) ∘ φ) *
      (Z.var (Z.lead (ψ p.base)) ∘ ψ))) = _
    rw [mul_mul_mul_comm]
    exact p.form_mul (h.pres _) (k.pres _)

lemma prod {W : PV} {s : W.Inf R} {ψ : Z → W} {g : Z → ℂ}
    (h : Tracks p q a φ d f) (k : Tracks r s b ψ d g) :
    Tracks (p.pair r) (q.pair s) (a * b) (fun z => (φ z.1, ψ z.2)) d
      (fun z => f z.1 * g z.2) := by
  have hf := h.reg.comp (X.reg_fst Z)
  have hs := k.reg.comp (X.reg_snd Z)
  have he (ij : (Y.prod W).ι) :
      (fun z : (X.prod Z) => f z.1 * g z.2) *
          ((Y.prod W).var ij ∘ fun z => (φ z.1, ψ z.2)) =
        fun z => (f * (Y.var (ofLex ij).1 ∘ φ)) z.1 * (g * (W.var (ofLex ij).2 ∘ ψ)) z.2 :=
    funext fun _ => mul_mul_mul_comm _ _ _ _
  refine ⟨hf.pair hs, ?_, (push_pair _ hf hs).trans ?_, ?_⟩
  · intro ij
    rw [he]
    exact X.prod_mem Z (h.pres _) (k.pres _)
  · rw [← push_push _ (X.reg_fst Z) h.reg, ← push_push _ (X.reg_snd Z) k.reg,
      ← fst, ← snd, pair_fst, pair_snd, h.push, k.push]
  · rw [Inf.factor, prod_lead, he, form_prod _ _ (h.pres _) (k.pres _),
      ← h.factor, ← k.factor]
    rfl

end Tracks
end SAV.PV.Inf
