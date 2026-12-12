module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Polynomial

namespace OAI.NumberTheory.Vojta.Unbounded

namespace Belyi

variable {K : Type*} [Field K] [CharZero K]

/-- Existence of a polynomial taking the prescribed marks, and all roots of
its derivative, into the two-point set. -/
private def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1

private lemma compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)

/-! ## Rational marks -/

private lemma exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩

variable (K) in
/-- Identify two marks and introduce no other critical points besides the
three indicated marks. The normalization ensures we can keep 0 and 1 in
the list. -/
private lemma merge {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc,
    fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hd))
      (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).mpr (by positivity))
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))

private lemma rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩

private lemma Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩

private lemma rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

/-! ## From algebraic to rational -/

variable (K) in
/-- The images of the roots of `p` under `f` can be covered by a polynomial
of degree no higher than `p`: take the minimal polynomial of `f mod p`. -/
private lemma cover_images {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | h n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)

private lemma algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)

/-! ## Reduced fiber polynomial -/

/-
The root-count rewrites in `dvd_of_dvd_derivative` and `dvd_support_pow`
are adapted from the proof of `Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul`
in Mathlib.FieldTheory.IsAlgClosed.Basic.
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/
/-- Multiplicity argument: `d` divides `P'`, so at every root of `P`, its
multiplicity is at most the multiplicity of `P` minus one. If in addition
every root of `d` is a root of `P`, then `d` divides `P`. -/
private lemma dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  classical
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _

/-- If `P` divides `P' E`, all roots of `P` are roots of `E`.
Thus `P` divides `E ^ deg P`. -/
private lemma dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

/-- With both hypotheses, the quotient `E = P/d` thus still
vanishes at every root of `P`. Here we descend that statement to ℚ. -/
private lemma quotient [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE

end Belyi

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]

/-- Belyi polynomial and polynomial for its marked fibers.
Every prescribed mark goes to 0 or 1 under `R`, since `E` divides `R(R-1)`.
Critical points also go to 0 or 1, since `R'` divides `R(R-1)`.
The power divisibility ensures that `E` vanishes at every point over 0
or 1. -/
public theorem exists_belyi (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := Belyi.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ aeval x (derivative R) = 0) :
      aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [natDegree_mul (ne_zero_of_natDegree_gt hR)
      (ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : derivative R ∣ derivative P := by
    unfold P
    rw [derivative_mul, derivative_sub, derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := Belyi.quotient hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hP)
    rw [hE, natDegree_mul hnz.1 hnz.2, natDegree_derivative] at hPdeg
    omega
  · have := map_dvd (aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hx => pow_ne_zero _ hx this

/-- Form for bounding the size of pullbacks of the marked set. -/
public theorem exists_belyi_small (S : Finset K) :
    ∃ f : K[X], 0 < f.natDegree ∧ ∃ T : Finset K, S ⊆ T ∧
      T.card ≤ f.natDegree + 1 ∧ ∀ x, x ∈ T ↔ f.eval x = 0 ∨ f.eval x = 1 := by
  classical
  obtain ⟨R, E, hR, hE, heq, hdvd, hS⟩ := exists_belyi S
  let T := (E.map (algebraMap ℚ K)).roots.toFinset
  have hT (x) : x ∈ T ↔ aeval x E = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (ne_zero_of_natDegree_gt
      (by rw [natDegree_map, hE]; exact Nat.succ_pos _)), IsRoot, eval_map, ← aeval_def]
  refine ⟨R.map (algebraMap ℚ K), by rwa [natDegree_map], T,
    fun x hx => (hT x).mpr (hS x hx), ?_, fun x => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_map, natDegree_map, hE]
  · rw [hT, eval_map, ← aeval_def, ← sub_eq_zero (b := 1), ← mul_eq_zero,
      ← map_one (aeval (R := ℚ) x), ← map_sub, ← map_mul]
    constructor
    · intro h
      rw [heq, map_mul, h, mul_zero]
    · intro h
      have := map_dvd (aeval x) hdvd
      rw [h, map_pow, zero_dvd_iff] at this
      exact of_not_not fun hx => pow_ne_zero _ hx this

end OAI.NumberTheory.Vojta.Unbounded
