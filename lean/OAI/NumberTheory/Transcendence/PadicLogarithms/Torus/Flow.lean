module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-!
# Flow calculus

A natural action of additive translation by matrices gives, over a characteristic zero
field, a nilpotent matrix (infinitesimal action). Evaluating polynomials on it depends
only on a finite jet. Truncated exponential series give the original action back.
We use this to make algebraic transport moves for logarithms, and to compare with
actual translations at archimedean and nonarchimedean places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial

structure Flow (Z : Type) [Fintype Z] [DecidableEq Z] where
  step {R : Type} [CommRing R] : R → Matrix Z Z R
  map_step {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (step x).map f = step (f x)
  step_zero {R : Type} [CommRing R] : step (0 : R) = 1
  step_add {R : Type} [CommRing R] (x y : R) : step (x+y) = step x * step y

namespace Flow

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
variable {R S : Type} [CommRing R] [CommRing S]

theorem map_apply (f : R →+* S) (x : R) (i j : Z) :
    f (F.step x i j) = F.step (f x) i j :=
  congrArg (fun A => A i j) (F.map_step f x)

def gen (R : Type) [CommRing R] : Matrix Z Z R :=
  .of fun i j => (F.step (X : R[X]) i j).coeff 1

theorem map_gen (f : R →+* S) :
    (F.gen R).map f = F.gen S := by
  ext i j
  simp only [gen, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map]
  have h := F.map_apply (mapRingHom f) X i j
  simp only [coe_mapRingHom, map_X] at h
  rw [h]

theorem eval_step (x : R) (i j : Z) :
    (F.step (X : R[X]) i j).eval x = F.step x i j := by
  have h := F.map_apply (evalRingHom x) X i j
  simpa using h

theorem gen_power_mem (A : Subring R) (h : ℕ) (i j : Z) :
    (F.gen R ^ h) i j ∈ A := by
  rw [← F.map_gen A.subtype, ← Matrix.map_pow _ _ _, Matrix.map_apply]
  exact Subtype.property _

theorem derivative_step [IsDomain R] [Infinite R] (i j : Z) :
    derivative (F.step (X : R[X]) i j) =
      ∑ k, C (F.gen R i k) * F.step X k j := by
  refine Polynomial.funext fun x => ?_
  have h : taylor x (F.step X i j) = F.step (taylor x X) i j :=
    F.map_apply (taylorAlgHom x).toRingHom X i j
  rw [← taylor_coeff_one, h, taylor_X, step_add, ← F.map_step C x,
    Matrix.mul_apply, finsetSum_coeff, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, coeff_mul_C, eval_mul, eval_C, eval_step]
  rfl

theorem gen_pow [IsDomain R] [Infinite R] (i j : Z) (h : ℕ) :
    (F.gen R ^ h) i j =
      (h.factorial : R) * (F.step (X : R[X]) i j).coeff h := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero,
      eval_step, step_zero]
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have heq := coeff_derivative (F.step (X : R[X]) i j) h
    rw [derivative_step, finsetSum_coeff] at heq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm _ (h.factorial : R), mul_assoc, mul_comm _ ((F.step X i j).coeff _),
      ← heq, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul, mul_left_comm]

theorem gen_pow_card :
    F.gen ℤ ^ Fintype.card Z = 0 := by
  have hnil : IsNilpotent (F.gen ℤ) := by
    refine ⟨univ.sup (fun ij : Z × Z =>
      (F.step (X : ℤ[X]) ij.1 ij.2).natDegree) + 1, ?_⟩
    ext i j
    rw [gen_pow, coeff_eq_zero_of_natDegree_lt, mul_zero, Matrix.zero_apply]
    refine Nat.lt_succ_of_le ?_
    exact le_sup (f := fun ij : Z × Z => (F.step (X : ℤ[X]) ij.1 ij.2).natDegree)
      (mem_univ (i,j))
  have cp : (F.gen ℤ).charpoly = X ^ Fintype.card Z :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h := Matrix.aeval_self_charpoly (F.gen ℤ)
  rwa [cp, map_pow, aeval_X] at h

theorem gen_pow_of_card_le (R : Type) [CommRing R] {h : ℕ} (hle : Fintype.card Z ≤ h) :
    F.gen R ^ h = 0 := by
  refine pow_eq_zero_of_le hle ?_
  rw [← F.map_gen (Int.castRingHom R), ← Matrix.map_pow, gen_pow_card]
  simp

/-- Evaluate a jet polynomial at the infinitesimal generator. -/
def jet : R[X] →ₐ[R] Matrix Z Z R := aeval (F.gen R)

theorem jet_eq_sum (p : R[X]) :
    F.jet p = ∑ h ∈ range (Fintype.card Z), p.coeff h • F.gen R ^ h := by
  rw [jet, aeval_eq_sum_range' (n := Fintype.card Z + p.natDegree + 1) (by omega)]
  refine (sum_subset (range_mono (by omega)) (fun h hh hn => ?_)).symm
  rw [F.gen_pow_of_card_le R (not_lt.mp (mt mem_range.mpr hn)), smul_zero]

theorem jet_apply (p : R[X]) (i j : Z) :
    F.jet p i j = ∑ h ∈ range (Fintype.card Z), p.coeff h * (F.gen R ^ h) i j := by
  rw [jet_eq_sum, Matrix.sum_apply]
  rfl

theorem jet_mem (A : Subring R) {p : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h ∈ A)
    (i j : Z) : F.jet p i j ∈ A := by
  rw [jet_apply]
  exact A.sum_mem fun h₀ h₁ => A.mul_mem (h _ (mem_range.mp h₁)) (F.gen_power_mem ..)

theorem map_jet (f : R →+* S) (p : R[X]) :
    (F.jet p).map f = F.jet (p.map f) := by
  ext i j
  rw [Matrix.map_apply, jet_apply, jet_apply, _root_.map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff_map, _root_.map_mul, ← F.map_gen f, ← Matrix.map_pow, Matrix.map_apply]

theorem jet_congr {p q : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h = q.coeff h) :
    F.jet p = F.jet q := by
  rw [jet_eq_sum, jet_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem jet_C_mul (x : R) (p : R[X]) :
    F.jet (C x * p) = x • F.jet p := by
  rw [← smul_eq_C_mul, map_smul]

theorem commute_gen [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) : Commute T (F.gen R) := by
  ext i j
  have eq : ∑ k, C (T i k) * F.step X k j = ∑ k, F.step X i k * C (T k j) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_step]
    exact congrArg (fun A => A i j) (h x)
  replace eq := congrArg (fun p => Polynomial.coeff p 1) eq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at eq
  exact eq

theorem commute_jet [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) (p : R[X]) : Commute T (F.jet p) := by
  rw [jet_eq_sum]
  exact Commute.sum_right _ _ _ fun i _ => ((F.commute_gen h).pow_right i).smul_right _

variable {K : Type} [Field K] [CharZero K]

theorem jet_exp {p : K[X]} {x : K}
    (hp : ∀ h < Fintype.card Z, p.coeff h = x ^ h / h.factorial) :
    F.jet p = F.step x := by
  ext i j
  rw [jet_apply, ← eval_step]
  set q := F.step (X : K[X]) i j
  rw [eval_eq_sum_range' (n := Fintype.card Z + q.natDegree + 1) (by omega)]
  have hf (h : ℕ) : (h.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  trans ∑ h ∈ range (Fintype.card Z), q.coeff h * x ^ h
  · refine sum_congr rfl fun h hh => ?_
    rw [hp h (mem_range.mp hh), gen_pow, ← mul_assoc, div_mul_cancel₀ _ (hf h), mul_comm]
  · refine sum_subset (range_mono (by omega)) (fun h _ hn => ?_)
    have hh := F.gen_pow (R := K) i j h
    rw [gen_pow_of_card_le _ _ (not_lt.mp (mt mem_range.mpr hn)), Matrix.zero_apply] at hh
    have : q.coeff h = 0 := (mul_eq_zero.mp hh.symm).resolve_left (hf h)
    rw [this, zero_mul]

end Flow

/-! ## Taylor polynomials -/

def pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) : R[X] :=
  ∑ h ∈ range t, monomial h (a h)

theorem coeff_pref {R : Type*} [Semiring R] {t h : ℕ} (a : ℕ → R) (hh : h < t) :
    (pref t a).coeff h = a h := by
  simp [pref, finsetSum_coeff, coeff_monomial, hh]

theorem natDegree_pref {R : Type*} [Semiring R] {t : ℕ} (a : ℕ → R) (ht : 0 < t) :
    (pref t a).natDegree < t := by
  have : (pref t a).natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun h hh =>
      (natDegree_monomial_le ..).trans (by rw [mem_range] at hh; omega))
  omega

theorem eval_pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) (x : R) :
    (pref t a).eval x = ∑ h ∈ range t, a h * x^h := by
  simp [pref, eval_finsetSum]

def expPoly {K : Type*} [Field K] (t : ℕ) (x : K) : K[X] :=
  pref t (fun h => x ^ h / h.factorial)

def taylorPoly (t : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ[X] :=
  pref t (fun h => iteratedDeriv h f x / h.factorial)

theorem coeff_taylorPoly {t h : ℕ} (f : ℂ → ℂ) (x : ℂ) (hh : h < t) :
    (taylorPoly t f x).coeff h = iteratedDeriv h f x / h.factorial :=
  coeff_pref _ hh

theorem iteratedDeriv_wave (h : ℕ) (a x : ℂ) :
    iteratedDeriv h (fun z => Complex.exp (a*z)) x = a ^ h * Complex.exp (a*x) := by
  have he : iteratedDeriv h Complex.exp = Complex.exp := by
    induction h with
    | zero => simp
    | succ h ih => rwa [iteratedDeriv_succ', Complex.deriv_exp]
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp, he]

theorem taylorPoly_wave_zero (t : ℕ) (a : ℂ) :
    taylorPoly t (fun z => Complex.exp (a*z)) 0 = expPoly t a := by
  simp only [taylorPoly, iteratedDeriv_wave, mul_zero, Complex.exp_zero, mul_one, expPoly]

/-! ## Entire-functions algebra -/

def entire : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  add_mem' hf hg := Differentiable.add hf hg
  mul_mem' hf hg := Differentiable.mul hf hg
  algebraMap_mem' _ := differentiable_const _

abbrev Entire := ↥entire

def ev (x : ℂ) : Entire →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp entire.val

namespace Entire

theorem ext {f g : Entire} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

theorem diff (f : Entire) : Differentiable ℂ (fun x => ev x f) := f.property

def z : Entire := ⟨id, differentiable_id⟩

@[simp] theorem ev_z (x : ℂ) : ev x z = x := rfl

def poly : ℂ[X] →ₐ[ℂ] Entire := aeval z

@[simp] theorem ev_poly (x : ℂ) (p : ℂ[X]) : ev x (poly p) = p.eval x := by
  rw [poly, ← aeval_algHom_apply, ev_z]
  rfl

def shift (a : ℂ) : Entire →ₐ[ℂ] Entire where
  toFun f := ⟨fun x => ev (x+a) f, (diff f).comp (differentiable_id.add_const a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem ev_shift (x a : ℂ) (f : Entire) : ev x (shift a f) = ev (x+a) f := rfl

end Entire

/-- `exp(a z)` as an entire function. -/
def wave (a : ℂ) : Entire :=
  ⟨fun x => Complex.exp (a*x), by
    show Differentiable ℂ _
    fun_prop⟩

@[simp] theorem ev_wave (x a : ℂ) : ev x (wave a) = Complex.exp (a*x) := rfl

theorem wave_add (a b : ℂ) : wave (a+b) = wave a * wave b := by
  refine Entire.ext fun x => ?_
  rw [ev_wave, add_mul, Complex.exp_add, _root_.map_mul, ev_wave, ev_wave]

theorem coeff_taylorPoly_mul {t h : ℕ} (f g : ℂ → ℂ) (x : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : h < t) :
    (taylorPoly t (f*g) x).coeff h =
      (taylorPoly t f x * taylorPoly t g x).coeff h := by
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only
  rw [Nat.cast_choose _ (by omega), coeff_taylorPoly _ _ (by omega),
    coeff_taylorPoly _ _ (by omega)]
  have : (↑h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  field_simp

namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_const (x a : ℂ) :
    F.jet (taylorPoly (Fintype.card Z) (fun _ => a) x) =
      algebraMap ℂ (Matrix Z Z ℂ) a := by
  rw [← F.jet.commutes]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_const, algebraMap_eq, coeff_C]
  split
  next he => simp [he]
  next => simp

/-- Evaluate an entire function at a point plus the infinitesimal generator. -/
def eval (x : ℂ) : Entire →ₐ[ℂ] Matrix Z Z ℂ where
  toFun f := F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x)
  map_one' := (F.jet_const x 1).trans (_root_.map_one _)
  map_zero' := (F.jet_const x 0).trans (_root_.map_zero _)
  commutes' := F.jet_const x
  map_mul' f g := by
    rw [← _root_.map_mul]
    exact F.jet_congr fun _ hh =>
      coeff_taylorPoly_mul _ _ x (Entire.diff f) (Entire.diff g) hh
  map_add' f g := by
    rw [← _root_.map_add]
    refine F.jet_congr fun h hh => ?_
    rw [coeff_add, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh,
      ← add_div, ← iteratedDeriv_add (Entire.diff f).contDiff.contDiffAt
        (Entire.diff g).contDiff.contDiffAt]
    rfl

theorem eval_eq (x : ℂ) (f : Entire) :
    F.eval x f = F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x) := rfl

theorem eval_z (x : ℂ) : F.eval x Entire.z = F.jet (X + C x) := by
  rw [eval_eq]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh]
  change iteratedDeriv h id x / _ = _
  rw [iteratedDeriv_id, coeff_add, coeff_X, coeff_C]
  match h with
  | 0 | 1 => simp
  | _ + 2 => simp

theorem eval_poly (x : ℂ) (p : ℂ[X]) :
    F.eval x (Entire.poly p) = F.jet (p.comp (X + C x)) := by
  rw [Entire.poly, ← aeval_algHom_apply, eval_z, aeval_algHom_apply]
  rfl

theorem jet_expPoly {K : Type} [Field K] [CharZero K] {t : ℕ}
    (ht : Fintype.card Z ≤ t) (a : K) : F.jet (expPoly t a) = F.step a :=
  F.jet_exp fun _ hh => coeff_pref _ (hh.trans_le ht)

theorem eval_wave (x a : ℂ) :
    F.eval x (wave a) = Complex.exp (a*x) • F.step a := by
  rw [eval_eq, ← F.jet_expPoly le_rfl, ← jet_C_mul]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, coeff_C_mul, expPoly, coeff_pref _ hh]
  simp only [ev_wave, iteratedDeriv_wave]
  ring

/-- Harmless constant for finite-jet evaluation. -/
def evalCost : ℝ :=
  1 + ∑ h ∈ range (Fintype.card Z), ∑ i, ∑ j, ‖(F.gen ℂ ^ h) i j‖

theorem evalCost_ge : 1 ≤ F.evalCost := by
  rw [evalCost]
  exact le_add_of_nonneg_right (by positivity)

theorem norm_eval_le {x : ℂ} (hx : ‖x‖ ≤ 1) {f : Entire} {b : ℝ}
    (hf : ∀ y, ‖y‖ ≤ 2 → ‖ev y f‖ ≤ b) (i j : Z) :
    ‖F.eval x f i j‖ ≤ b * F.evalCost := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf 0 (by simp))
  have hs : ∀ y ∈ Metric.sphere x 1, ‖ev y f‖ ≤ b := by
    intro y hy
    apply hf
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    simpa using (norm_add_le (y-x) x).trans (show _ ≤ 2 by linarith)
  rw [eval_eq, jet_apply, evalCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
  rw [mul_sum]
  refine norm_sum_le_of_le _ (fun h hh => ?_)
  rw [coeff_taylorPoly _ _ (mem_range.mp hh), norm_mul, norm_div, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hb
  · rw [div_le_iff₀' (by positivity)]
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h one_pos
      (Entire.diff f).diffContOnCl hs
  · trans ∑ j, ‖(F.gen ℂ ^ h) i j‖
    · exact single_le_sum (f := fun j => ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ j)
    · exact single_le_sum (f := fun i => ∑ j, ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ i)

end Flow
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
