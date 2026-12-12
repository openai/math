module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Letters
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Observing a family of Tate matrices

`ObsData` fixes parameters to extract operators associated to letters. Given a family
of comparison matrices, `series` is its full expansion into words: at each word we
take the matrix product of operators for its letters. This is finite, and functorial.
The path comparison matrices of punctured affine lines will be shown (for suitable
parameters over a totally complex number field) to generate all words this way.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Matrix NumberField

structure ObsData (F J : Type) [Field F] where
  σ : F →+* ℂ
  κ : ℂ →ₗ[ℚ] (J →₀ ℂ)
  kill : κ tatePeriod = 0

namespace ObsData

variable {F J : Type} [Field F] (d : ObsData F J)

lemma κ_eq_of_exp_eq {x y : ℂ} (h : Complex.exp x = Complex.exp y) :
    d.κ x = d.κ y := by
  obtain ⟨n,rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [map_add, ← tatePeriod, ← zsmul_eq_mul, map_zsmul, d.kill, smul_zero, add_zero]

/-- Projected log class on the multiplicative group. -/
def log (a : F) : J →₀ ℂ := d.κ (Complex.log (d.σ a))

lemma κ_eq_log {x : ℂ} {a : F} (h : Complex.exp x = d.σ a) :
    d.κ x = d.log a := d.κ_eq_of_exp_eq (by rw [← h, Complex.exp_log (Complex.exp_ne_zero _)])

lemma log_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    d.log (a*b) = d.log a + d.log b := by
  unfold log
  rw [← map_add]
  apply d.κ_eq_of_exp_eq
  rw [Complex.exp_add, Complex.exp_log, Complex.exp_log, Complex.exp_log, map_mul]
  · exact ((map_ne_zero _).mpr hb)
  · exact ((map_ne_zero _).mpr ha)
  · exact (map_ne_zero _).mpr (mul_ne_zero ha hb)

@[simp] lemma log_one : d.log 1 = 0 := by simp [log]

def logHom : Additive (Fˣ) →+ (J →₀ ℂ) where
  toFun a := d.log a.toMul
  map_zero' := d.log_one
  map_add' a b := d.log_mul a.toMul.ne_zero b.toMul.ne_zero

def Spans : Prop := Submodule.span ℂ (Set.range (fun a : Fˣ => d.log a)) = ⊤

def emb : Letter F J → (F →+* ℂ)
  | .low _ => d.σ
  | .high v _ => v.embedding

def op : Letter F J → Op
  | .low j => .low (Finsupp.lapply j ∘ₗ d.κ) (by simp [d.kill])
  | .high _ k => .high k

@[simp] lemma op_wt (a) : (d.op a).wt = a.wt := by cases a <;> rfl

variable {n : Type} [Fintype n] [DecidableEq n] (P : (F →+* ℂ) → TMatrix n)

/-- Operator for a letter. The degrees are read at d.σ; in applications they're constant. -/
def obs (a : Letter F J) : Matrix n n ℂ :=
  shiftPart (P d.σ).deg (P d.σ).deg a.wt ((d.op a).raw (P (d.emb a)))

lemma obs_apply (a i j) :
    d.obs P a i j = if (P d.σ).deg i - (P d.σ).deg j = a.wt then
      (d.op a).raw (P (d.emb a)) i j else 0 := rfl

lemma obs_degree (a i j) (h : d.obs P a i j ≠ 0) :
    (P d.σ).deg i = (P d.σ).deg j + a.wt := by
  rw [obs_apply] at h
  split at h
  · omega
  · contradiction

lemma obs_low (b i j) : d.obs P (.low b) i j =
    if (P d.σ).deg i - (P d.σ).deg j = 1 then
      d.κ (tatePeriod * (P d.σ).unip i j) b else 0 := rfl

lemma obs_high (v k i j) : d.obs P (.high v k) i j =
    if (P d.σ).deg i - (P d.σ).deg j = (k:ℤ)+2 then
      (P v.embedding).logSV i j else 0 := by
  rw [obs_apply, Letter.wt_high, Nat.cast_add, Nat.cast_ofNat]; rfl

lemma obs_finite [NumberField F] (i j) :
    {a | d.obs P a i j ≠ 0}.Finite := by
  apply support_finite_of_low (N := ((P d.σ).deg i - (P d.σ).deg j).toNat)
  · simp_rw [d.obs_low]
    by_cases h : (P d.σ).deg i - (P d.σ).deg j = 1
    · simp_rw [ite_eq_left h]
      exact Finsupp.hasFiniteSupport _
    · simp [h]
  · intro a ha
    rw [d.obs_degree _ _ _ _ ha]
    omega

lemma obs_eq_mat {w : n → ℤ} (h : ∀ σ, (P σ).deg = w) (a) :
    d.obs P a = (d.op a).mat (P (d.emb a)) := by
  rw [obs, Op.mat, op_wt, h, h]

lemma obs_twist (k : ℤ) (a : Letter F J) :
    d.obs (fun σ => (P σ).twist k) a = d.obs P a := by
  ext i j
  cases a with
  | low => simp [obs_low]
  | high => simp [obs_high]

lemma prod_degree {w : List (Letter F J)} {i j} (h : (w.map (d.obs P)).prod i j ≠ 0) :
    (P d.σ).deg i = (P d.σ).deg j + weight w :=
  prod_weight (d.obs_degree P) h

section Series
variable [NumberField F]

/-- Matrix coefficient as a linear combination of words. -/
def series : Matrix n n (List (Letter F J) →₀ ℂ) :=
  .of fun i j => Finsupp.ofSupportFinite _
    (prod_support_finite (d.obs_degree P) (d.obs_finite P) i j)

lemma series_apply (i j w) : d.series P i j w = (w.map (d.obs P)).prod i j := rfl

lemma series_nil (i j) : d.series P i j [] = if i = j then 1 else 0 := rfl

lemma series_cons (i j a w) :
    d.series P i j (a :: w) = ∑ k, d.obs P a i k * d.series P k j w := rfl

lemma series_weight {i j w} (h : d.series P i j w ≠ 0) :
    (P d.σ).deg i = (P d.σ).deg j + weight w := d.prod_degree P h

lemma series_twist (k : ℤ) :
    d.series (fun σ => (P σ).twist k) = d.series P := by
  ext i j w
  rw [series_apply, series_apply, funext (d.obs_twist P k)]

end Series

lemma obs_natural {m : Type} [Fintype m] [DecidableEq m]
    (Q : (F →+* ℂ) → TMatrix m)
    {u v} (hp : ∀ σ, (P σ).deg = u) (hq : ∀ σ, (Q σ).deg = v)
    (f : Matrix m n ℂ)
    (hf : ShiftHomog v u 0 f)
    (hr : ∀ i j, ∃ r : ℚ, f i j = r)
    (h : ∀ σ, ∃ fB : Matrix m n ℂ, f * (P σ).P.val = (Q σ).P.val * fB ∧
      ∀ i j, ∃ r : ℚ, fB i j = r) (a : Letter F J) :
    f * d.obs P a = d.obs Q a * f := by
  rw [d.obs_eq_mat _ hp, d.obs_eq_mat _ hq]
  obtain ⟨fB, h1, h2⟩ := h (d.emb a)
  exact Op.natural _ _ _ f fB (by rwa [hq, hp]) h1 hr h2

end ObsData

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
