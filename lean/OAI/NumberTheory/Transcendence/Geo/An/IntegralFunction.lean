module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
import OAI.NumberTheory.Transcendence.Shared.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.Filter.Germ.Basic

/-!
# Continuous integral functions

An entire function of one variable can be shown polynomial when it satisfies a
monic polynomial equation, by Liouville. We prove here that continuity already
suffices, even in several variables. This is useful for proving connectivity.
-/

noncomputable section

open Filter Topology Polynomial

namespace OAI.NumberTheory.Transcendence.Analytic

namespace IntegralFunction

open scoped nonZeroDivisors

/-- If the target is a reduced algebra over the fraction field,
one can enforce a simple-root equation. -/
theorem simple {R B : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [IsReduced B] (φ : R →+* B) (hφ : ∀ y : R⁰, IsUnit (φ y))
    {p : R[X]} (hp : p ≠ 0) {x : B} (hx : eval₂ φ x p = 0) :
    ∃ q : R[X], eval₂ φ x q = 0 ∧ IsUnit (eval₂ φ x (derivative q)) := by
  let i := algebraMap R (FractionRing R)
  let g : FractionRing R →+* B := IsLocalization.lift hφ
  have e : g.comp i = φ := IsLocalization.lift_comp hφ
  let E := eval₂RingHom g x
  have nz : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff (IsFractionRing.injective ..)).mpr hp
  have ev : E (p.map i) = 0 := by simp [E, eval₂_map, e, hx]
  obtain ⟨r,n,sq,_,d⟩ := exists_squarefree_dvd_pow_of_ne_zero nz
  have er : E r = 0 := by
    refine IsReduced.eq_zero _ ⟨n,?_⟩
    simpa only [ev, map_pow, zero_dvd_iff] using map_dvd E d
  have eu : IsUnit (E (derivative r)) := by
    have : CharZero (FractionRing R) := ⟨fun a b e =>
      Nat.cast_injective (R := R) ((IsFractionRing.injective R (FractionRing R)) (by simpa))⟩
    have : r.Separable := PerfectField.separable_iff_squarefree.mpr sq
    simpa only [er, isCoprime_zero_left] using (IsCoprime.map this E)
  let q := IsLocalization.integerNormalization R⁰ r
  obtain ⟨c,hc,h⟩ := IsLocalization.integerNormalization_spec R⁰ r
  have hq : q.map i = C (i c) * r := h.trans (Algebra.smul_def _ _)
  have ic : IsUnit (i c) := IsLocalization.map_units (FractionRing R) (⟨c,hc⟩ : R⁰)
  have em (b) : eval₂ φ x b = E (b.map i) := by simp [E, eval₂_map, e]
  refine ⟨q, ?_, ?_⟩
  · rw [em,hq,map_mul,er,mul_zero]
  · rw [em, ← derivative_map, hq, derivative_C_mul, map_mul]
    exact ((ic.map C).map E).mul eu

variable {f : ℂ → ℂ} {p : ℂ[X][X]}

theorem germ_reduced (l : Filter ℂ) : IsReduced (Germ l ℂ) where
  eq_zero x := Germ.inductionOn x fun _ ⟨n,h⟩ =>
    Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono fun _ e => IsReduced.eq_zero _ ⟨n,e⟩)

theorem germ_unit (l : Filter ℂ) (f : ℂ → ℂ) :
    IsUnit (Germ.coeRingHom l f) ↔ ∀ᶠ z in l, f z ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨x,h⟩
    induction x using Germ.inductionOn with
    | _ g => exact (Germ.coe_eq.mp h).mono fun _ e => left_ne_zero_of_mul_eq_one e
  · exact fun h => ⟨Germ.coeRingHom l f⁻¹,
      Germ.coe_eq.mpr (h.mono fun _ h => mul_inv_cancel₀ h)⟩

theorem exists_simple (hp : p ≠ 0) (hf : ∀ z, eval₂ (evalRingHom z) (f z) p = 0) :
    ∃ q : ℂ[X][X], ∀ᶠ z in cofinite, eval₂ (evalRingHom z) (f z) q = 0 ∧
      eval₂ (evalRingHom z) (f z) (derivative q) ≠ 0 := by
  let i : ℂ[X] →+* (ℂ → ℂ) := RingHom.pi evalRingHom
  let g : (ℂ → ℂ) →+* Germ cofinite ℂ := Germ.coeRingHom _
  have h (y : ℂ[X]⁰) : IsUnit (g.comp i (y : ℂ[X])) := by
    apply (germ_unit _ _).mpr
    rw [eventually_cofinite]
    simpa [i] using Polynomial.finite_setOfPred_isRoot (nonZeroDivisors.coe_ne_zero y)
  have e (q) : eval₂ (g.comp i) (g f) q =
      g (fun z => eval₂ (evalRingHom z) (f z) q) := by
    rw [← hom_eval₂]
    exact congrArg g (funext fun z => q.hom_eval₂ i (Pi.evalRingHom (fun _ : ℂ => ℂ) z) f)
  have := germ_reduced cofinite
  obtain ⟨q,hq,e'⟩ := simple (g.comp i) h hp (x := g f) (by
    rw [e, show (fun z => eval₂ _ (f z) p) = 0 from funext hf, map_zero])
  rw [e] at hq e'
  exact ⟨q, (Germ.coe_eq.mp hq).and ((germ_unit _ _).mp e')⟩

theorem continuous_eval (hc : Continuous f) (q : ℂ[X][X]) :
    Continuous (fun z => eval₂ (evalRingHom z) (f z) q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval₂_monomial]
    exact a.differentiable.continuous.mul (hc.pow _)

theorem diff (hc : Continuous f) {x : ℂ} {q : ℂ[X][X]}
    (h : ∀ᶠ z in 𝓝 x, eval₂ (evalRingHom z) (f z) q = 0)
    (h' : eval₂ (evalRingHom x) (f x) (derivative q) ≠ 0) :
    DifferentiableAt ℂ f x := by
  let b := C (f x)
  let p := -q.eval b
  obtain ⟨r,hr⟩ : X - C b ∣ q + C p :=
    dvd_iff_isRoot.mpr (by simp [IsRoot,p])
  replace hr : q = (X - C b) * r - C p := eq_sub_iff_add_eq.mpr hr
  let g (z) := eval₂ (evalRingHom z) (f z) r
  have hg : Continuous g := continuous_eval hc r
  have gx : g x ≠ 0 := by
    rw [hr] at h'
    simpa [eval₂_add, eval₂_mul, b, g] using h'
  have e : ∀ᶠ z in 𝓝 x, (f z - f x) * g z = p.eval z := by
    rw [hr] at h
    simpa [eval₂_mul, b, g, sub_eq_zero] using h
  have px : p.eval x = 0 := by simpa using e.self_of_nhds.symm
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (((hasDerivAt_iff_tendsto_slope.mp (p.hasDerivAt x)).div
      hg.continuousAt.continuousWithinAt gx).congr' ?_)).differentiableAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (e.and (hg.continuousAt.eventually_ne gx))] with z hz
  simp [slope, px, ← hz.1, ← mul_assoc, hz.2]

theorem entire (hc : Continuous f) (hp : p ≠ 0)
    (hf : ∀ z, eval₂ (evalRingHom z) (f z) p = 0) : Differentiable ℂ f := by
  obtain ⟨q,hq⟩ := exists_simple hp hf
  intro x
  have h := hq.filter_mono (nhdsNE_le_cofinite (a := x))
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ?_ hc.continuousAt).differentiableAt
  filter_upwards [h] with y hy
  exact diff hc (((isClosed_compl_iff.mp (mem_cofinite.mp hq).isClosed).eventually_mem hy).mono
    fun _ hz => hz.1) hy.2

open Asymptotics Bornology
open scoped NNReal

theorem univariate (hc : Continuous f) (hp : p.Monic)
    (hf : ∀ z, eval₂ (evalRingHom z) (f z) p = 0) {n : ℕ}
    (hn : ∀ i < p.natDegree, (p.coeff i).natDegree ≤ n) :
    ∃ r : ℂ[X], r.natDegree ≤ n ∧ ∀ z, f z = r.eval z := by
  apply (entire hc hp.ne_zero hf).exists_polynomial_of_isBigO
  have aux (q : ℂ[X]) (hq : q.natDegree ≤ n) :
      (fun z => ‖q.eval z‖) =O[cobounded ℂ] (fun z => z^n) := by
    have hd : q.degree ≤ (X^n : ℂ[X]).degree := by
      rw [degree_X_pow]
      exact degree_le_natDegree.trans (by exact_mod_cast hq)
    simpa using (isBigO_cobounded_of_degree_le hd).norm_left
  have h : (fun z => (∑ i ∈ Finset.range p.natDegree, ‖(p.coeff i).eval z‖) + 1)
      =O[cobounded ℂ] (fun z => z^n) := by
    simpa only [Finset.sum_apply] using
      (IsBigO.sum fun i hi => aux _ (hn i (Finset.mem_range.mp hi))).add
        (by simpa using aux 1 (by simp))
  refine (isBigO_of_le _ (fun z => ?_)).trans h
  have hm := hp.map (evalRingHom z)
  have b := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero
    (a := f z) (by simpa [IsRoot, eval_map] using hf z)
  rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one, hp.natDegree_map] at b
  have b' : ‖f z‖₊ ≤ (∑ i ∈ Finset.range p.natDegree, ‖(p.coeff i).eval z‖₊) + 1 := by
    refine b.le.trans (add_le_add (Finset.sup_le fun i hi => ?_) le_rfl)
    rw [coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖(p.coeff i).eval z‖₊) (fun _ _ => bot_le) hi
  exact le_trans (by simpa using NNReal.coe_le_coe.mpr b') (le_abs_self _)

variable {ι : Type*} [DecidableEq ι]

def line (i : ι) (x : ι → ℂ) : MvPolynomial ι ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C (Function.update (C ∘ x) i X)

theorem eval_line (i : ι) (x : ι → ℂ) (z : ℂ) :
    (evalRingHom z).comp (line i x) = MvPolynomial.eval (Function.update x i z) := by
  ext b
  · simp [line]
  · by_cases e : b = i <;> simp [line, e]

theorem bound_line (i : ι) (p : MvPolynomial ι ℂ) :
    ∃ n, ∀ x, (line i x p).natDegree ≤ n := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [line]⟩
  | add p q hp hq =>
    obtain ⟨n,hp⟩ := hp
    obtain ⟨m,hq⟩ := hq
    exact ⟨max n m, fun x => by
      rw [map_add]
      exact (natDegree_add_le ..).trans (max_le_max (hp x) (hq x))⟩
  | mul_X p j hp =>
    obtain ⟨n,hp⟩ := hp
    refine ⟨n + 1, fun x => ?_⟩
    rw [map_mul]
    refine natDegree_mul_le.trans (Nat.add_le_add (hp x) ?_)
    by_cases e : j = i <;> simp [line, e]

theorem along_line {f : (ι → ℂ) → ℂ} (hc : Continuous f)
    {p : Polynomial (MvPolynomial ι ℂ)} (hp : p.Monic)
    (hf : ∀ x, eval₂ (MvPolynomial.eval x) (f x) p = 0) (i : ι) :
    ∃ n : ℕ, ∀ x, ∃ r : ℂ[X], r.natDegree ≤ n ∧
      ∀ z, f (Function.update x i z) = r.eval z := by
  choose n hn using fun j => bound_line i (p.coeff j)
  refine ⟨(Finset.range p.natDegree).sup n, fun x =>
    univariate (hc.comp (by fun_prop)) (hp.map (line i x)) ?_ ?_⟩
  · intro z
    rw [eval₂_map, eval_line]
    exact hf _
  · rw [hp.natDegree_map]
    exact fun j hj => by
      rw [coeff_map]
      exact (hn j x).trans (Finset.le_sup (Finset.mem_range.mpr hj))

theorem interpolation {f : (ι → ℂ) → ℂ}
    (h : ∀ i, ∃ n : ℕ, ∀ x, ∃ r : ℂ[X], r.natDegree ≤ n ∧
      ∀ z, f (Function.update x i z) = r.eval z)
    (s : Finset ι) (a : ι → ℂ) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, f (fun i => if i ∈ s then x i else a i) =
      MvPolynomial.eval x p := by
  induction s using Finset.induction_on generalizing a with
  | empty => exact ⟨MvPolynomial.C (f a), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n,h⟩ := h i
    choose p hp using fun z => ih (Function.update a i z)
    let t := Finset.range (n + 1)
    let v : ℕ → ℂ := Nat.cast
    let b := Lagrange.basis t v
    refine ⟨∑ j ∈ t, p (v j) * eval₂ MvPolynomial.C (MvPolynomial.X i) (b j),
      fun x => ?_⟩
    let y (k) := if k ∈ insert i s then x k else a k
    obtain ⟨r,hr,er⟩ := h y
    have ev (j) : MvPolynomial.eval x (p (v j)) = r.eval (v j) := by
      rw [← hp, ← er]
      refine congrArg f (funext fun k => ?_)
      by_cases e : k = i <;> simp [e, hi, y]
    have e : y i = x i := by simp [y]
    have hd : r.degree < t.card :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simp [t, hr]))
    have rxy := er (y i)
    rw [Function.update_eq_self,e] at rxy
    change f y = _
    rw [rxy, Lagrange.eq_interpolate (v := v) Nat.cast_injective.injOn hd,
      Lagrange.interpolate_apply, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, map_mul, ev, hom_eval₂, MvPolynomial.eval_X,
      show (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id _ by ext; simp]
    rfl

end IntegralFunction

/-- A continuous integral function on complex affine space is polynomial. -/
public theorem polynomial_of_integral {ι : Type*} [Finite ι] {f : (ι → ℂ) → ℂ}
    (hc : Continuous f) {p : Polynomial (MvPolynomial ι ℂ)}
    (hp : p.Monic) (hf : ∀ x, p.eval₂ (MvPolynomial.eval x) (f x) = 0) :
    ∃ q : MvPolynomial ι ℂ, ∀ x, f x = MvPolynomial.eval x q := by
  classical
  cases nonempty_fintype ι
  simpa using IntegralFunction.interpolation (IntegralFunction.along_line hc hp hf)
    Finset.univ 0

end OAI.NumberTheory.Transcendence.Analytic
