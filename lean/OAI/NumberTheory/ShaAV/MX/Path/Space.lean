module

public import OAI.NumberTheory.ShaAV.MX.Eval.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Spaces of simultaneous evaluations

The coefficients allowed in a linear combination are series in the
**probe variable alone**.
-/

@[expose] public section
noncomputable section

open MvPowerSeries

namespace SAV.MX.Path

variable {X : AV} (b : X.ι → ℂ) (l : ℕ)
variable {σ S : Type} (x : S → X.Arc (Unit ⊕ σ))

abbrev Series (σ : Type) := MvPowerSeries (Unit ⊕ σ) ℂ

/-- Simultaneous output from a section with probe coefficient. -/
def out (n : ℕ) (f : X → ℂ) (a : MvPowerSeries Unit ℂ) (s : S) : Series σ :=
  frameEval X b l n (x s) f * rename Sum.inl a

/-- Space allowing combinations of outputs. -/
def space (n : ℕ) : Submodule ℂ (S → Series σ) :=
  Submodule.span ℂ { F | ∃ f ∈ X.forms (4^l*n), ∃ a, F = out b l x n f a }

variable {n m : ℕ} {f : X → ℂ}


lemma out_mem (hf : f ∈ X.forms (4^l*n)) (a) :
    out b l x n f a ∈ space b l x n :=
  Submodule.subset_span ⟨f, hf, a, rfl⟩

private lemma out_mul {g} (hf : f ∈ X.forms (4^l*n)) (hg : g ∈ X.forms (4^l*m)) (a c) :
    out b l x n f a * out b l x m g c = out b l x (n+m) (f*g) (a*c) := by
  funext s
  rw [Pi.mul_apply, out, out, out, frameEval_mul X _ _ _ hf hg, map_mul, mul_mul_mul_comm]

lemma space_mul : space b l x n * space b l x m ≤ space b l x (n+m) := by
  rw [space, space, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f,hf,a,rfl⟩, _, ⟨g,hg,c,rfl⟩, rfl⟩
  dsimp only
  rw [out_mul _ _ _ hf hg]
  exact out_mem b l x (by rw [mul_add]; exact X.mul_mem hf hg) _

private lemma out_zero (x' : S → X.Arc (Unit ⊕ σ)) (hf : f ∈ X.forms (4^l*0)) (a) :
    out b l x 0 f a = out b l x' 0 f a := by
  rw [mul_zero, X.forms_zero, Submodule.mem_one] at hf
  obtain ⟨c,rfl⟩ := hf
  rw [show algebraMap ℂ (X → ℂ) c = fun _ => c from rfl]
  funext s
  simp [out, frameEval]

/-- Iterate a one-block comparison (even without probe coefficients there). -/
lemma extend_out (x' : S → X.Arc (Unit ⊕ σ)) (u : S → Series σ)
    (h : ∀ f ∈ X.forms (4^l*n),
      u * out b l x' n f 1 ∈ space b l x m)
    (t : ℕ) (hf : f ∈ X.forms (4^l*(n*t))) (a) :
    u^t * out b l x' (n*t) f a ∈ space b l x (m*t) := by
  induction t generalizing f with
  | zero =>
    rw [mul_zero] at hf
    rw [mul_zero, mul_zero, pow_zero, one_mul, out_zero b l x' x hf]
    exact out_mem _ _ _ hf a
  | succ t ih =>
    rw [Nat.mul_succ] at hf
    rw [Nat.mul_succ, Nat.mul_succ]
    have e : X.forms (4^l*(n*t+n)) = X.forms (4^l*(n*t)) * X.forms (4^l*n) := by
      rw [X.forms_mul, mul_add]
    rw [e] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem f hf g hg =>
      have ht := out_mul b l x' hf hg a 1
      rw [mul_one] at ht
      rw [pow_succ, ← ht, mul_mul_mul_comm]
      exact space_mul b l x (Submodule.mul_mem_mul (ih hf) (h g hg))
    | add f hf g hg ihf ihg =>
      rw [← e] at hf hg
      have ht : out b l x' (n*t+n) (f+g) a = out b l x' (n*t+n) f a + out b l x' (n*t+n) g a := by
        funext s
        rw [Pi.add_apply, out, out, out, frameEval_add X _ _ _ _ hf hg, add_mul]
      rw [ht, mul_add]
      exact Submodule.add_mem _ ihf ihg

variable [X.Standard]

lemma frameEval_ratio (ξ : X.Arc σ) (hx : frame X b l ξ.base ≠ 0)
    (hf : f ∈ X.forms (4^l*n)) :
    ξ.eval (f / frame X b l ^ n) = frameEval X b l n ξ f := by
  rw [ξ.eval_ratio hf (X.pow_mem (frame_mem X b l) n) (pow_ne_zero _ hx), frameEval,
    mul_comm (4^l), ξ.form_pow (frame_mem X b l), ← Ring.inverse_pow, series_inverse]

lemma frameEval_frame (ξ : X.Arc σ) (hx : frame X b l ξ.base ≠ 0) (k) :
    frameEval X b l k ξ (frame X b l ^ k) = 1 := by
  rw [frameEval, mul_comm (4^l), ξ.form_pow (frame_mem X b l), ← mul_pow,
    ← series_inverse, Ring.mul_inverse_cancel _ (ξ.unit_form.mpr hx), one_pow]

lemma space_mono (hx : ∀ s, frame X b l (x s).base ≠ 0) (h : n ≤ m) :
    space b l x n ≤ space b l x m := by
  obtain ⟨k,rfl⟩ := exists_add_of_le h
  have e : out b l x k (frame X b l ^ k) 1 = 1 := by
    funext s
    simp [out, frameEval_frame b l _ (hx s)]
  have h₁ := out_mem b l x (X.pow_mem (frame_mem X b l) k) 1
  rw [e] at h₁
  intro y hy
  simpa using space_mul b l x (Submodule.mul_mem_mul hy h₁)

end SAV.MX.Path
