module

public import OAI.RingTheory.AdditivePolynomial
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.Funext
public import OAI.RingTheory.Frobenius.PBasis
import OAI.RingTheory.Frobenius.GeometricallyReduced
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Anisotropic additive presentations

Over an infinite field of characteristic `p`, the values of any polynomial law
vanishing at zero generate the same additive subgroup as the values of a finite
family of additive polynomials with anisotropic principal part. This holds on
every algebra over the field.

A simultaneous Waring lemma supplies the additive generators. Shearing a
degree-minimal presentation proves anisotropy. A projection argument using
Frobenius shows that anisotropy persists under extensions preserving
p-independence of a p-basis.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.AdditivePolynomial

/-!
## Anisotropy
-/

section Anisotropy

open Finset Polynomial

variable {k ι : Type*} [Field k] [Fintype ι]

/-- Only the zero vector annihilates the sum of the leading monomials. -/
def AnisotropicLeadingTerms (P : ι → k[X]) : Prop :=
  ∀ x : ι → k, ∑ i, (P i).leadingCoeff * x i ^ (P i).natDegree = 0 → x = 0

/-- A family of additive polynomials with anisotropic principal part. -/
structure AnisotropicPresentation (p : ℕ) (P : ι → k[X]) : Prop where
  additive : ∀ i, IsAdditivePolynomial p (P i)
  ne_zero : ∀ i, P i ≠ 0
  anisotropic : AnisotropicLeadingTerms P

section

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The sum of the additive polynomials evaluated coordinatewise over a base algebra. -/
def columnMap (p : ℕ) [Fact p.Prime] [CharP k p]
    {P : ι → k[X]} (hP : ∀ i, IsAdditivePolynomial p (P i))
    (A : Type*) [CommRing A] [Algebra k A] :
    (ι → A) →+ A where
  toFun x := ∑ i, aeval (x i) (P i)
  map_zero' := sum_eq_zero fun i _ => (hP i).aeval_zero
  map_add' := by
    intro x y
    nontriviality A
    have : CharP A p := charP_of_injective_algebraMap
      (algebraMap k A).injective p
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (hP i).aeval_add _ _)

theorem columnMap_single [DecidableEq ι] {P : ι → k[X]}
    (hP : ∀ i, IsAdditivePolynomial p (P i)) {A : Type*} [CommRing A] [Algebra k A]
    (i : ι) (x : A) :
    columnMap p hP A (Pi.single i x) = aeval x (P i) := by
  change ∑ _, _ = _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact (hP j).aeval_zero
  · simp

theorem map_columnMap {P : ι → k[X]} (hP : ∀ i, IsAdditivePolynomial p (P i))
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (x : ι → A) :
    φ (columnMap p hP A x) = columnMap p hP B (φ ∘ x) := by
  change φ (∑ _, _) = ∑ i, aeval (φ (x i)) (P i)
  simp only [map_sum, aeval_algHom, AlgHom.comp_apply]

end

/-- Polynomial path rigidity for anisotropic principal part, via leading terms. -/
theorem AnisotropicLeadingTerms.natDegree_eq_zero {P : ι → k[X]}
    (hP : AnisotropicLeadingTerms P) (hpos : ∀ i, 0 < (P i).natDegree)
    (x : ι → k[X]) (hx : (∑ i, (P i).comp (x i)).natDegree = 0) (j) :
    (x j).natDegree = 0 := by
  by_contra hn
  let d (i) := (P i).natDegree * (x i).natDegree
  obtain ⟨t, -, ht⟩ := exists_max_image univ d ⟨j, mem_univ j⟩
  have hd : 0 < d t := lt_of_lt_of_le
    (mul_pos (hpos j) (Nat.pos_of_ne_zero hn))
    (ht j (mem_univ j))
  have hd' (i) (he : d i = d t) : (x i).natDegree ≠ 0 := by
    intro h
    exact hd.ne' (by rw [← he]; simp [d, h])

  let y (i) := if d i = d t then (x i).leadingCoeff else 0
  have hy : y = 0 := by
    apply hP
    rw [← coeff_eq_zero_of_natDegree_lt (hx.trans_lt hd), finsetSum_coeff]
    refine sum_congr rfl (fun i hi => ?_)
    obtain he | hlt := (ht i hi).eq_or_lt
    · simp only [y, he, ite_true]
      rw [← he]
      exact (coeff_comp_degree_mul_degree (hd' i he)).symm
    · rw [show y i = 0 from ite_eq_right hlt.ne, zero_pow (hpos i).ne', mul_zero]
      exact (coeff_eq_zero_of_natDegree_lt (natDegree_comp.trans_lt hlt)).symm
  have hx0 : x t = 0 := by simpa [y] using congrFun hy t
  exact hd' t rfl (by simp [hx0])

namespace AnisotropicPresentation

variable {p : ℕ} [Fact p.Prime] {P : ι → k[X]}

theorem natDegree_pos (hP : AnisotropicPresentation p P) (i) : 0 < (P i).natDegree :=
  (hP.additive i).natDegree_pos (hP.ne_zero i)

theorem eq_zero_of_columnMap_eq_zero [CharP k p] (hP : AnisotropicPresentation p P) (x : ι → k[X])
    (hz : ∀ i, (x i).eval 0 = 0) (hx : columnMap p hP.additive _ x = 0) :
    x = 0 := by
  change ∑ i, (P i).comp (x i) = 0 at hx
  ext1 i
  rw [eq_C_of_natDegree_eq_zero (hP.anisotropic.natDegree_eq_zero hP.natDegree_pos x (by simp [hx]) i),
    coeff_zero_eq_eval_zero, hz, C_0]
  rfl

end AnisotropicPresentation

end Anisotropy

/-!
## Rigidity of polynomial laws
-/

section Rigidity

open MvPolynomial

universe u

variable {k : Type u} [Field k] [Infinite k] {σ : Type}

/-- A polynomial law which vanishes on based paths already vanishes identically. -/
theorem eq_zero_of_based_paths
    (f : ∀ {A : Type u} [CommRing A] [Algebra k A], (σ → A) → A)
    (hn : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (φ : A →ₐ[k] B) x, φ (f x) = f (φ ∘ x))
    (h : ∀ x : σ → Polynomial k, Polynomial.aeval (0 : k) ∘ x = 0 → f x = 0)
    {A : Type u} [CommRing A] [Algebra k A] (x : σ → A) : f x = 0 := by
  suffices f (X : σ → MvPolynomial σ k) = 0 by
    simpa only [this, map_zero, Function.comp_def, aeval_X] using
      (hn (aeval x) (X : σ → MvPolynomial σ k)).symm
  apply MvPolynomial.funext
  intro y
  rw [map_zero, ← aeval_eq_eval, hn,
    show aeval y ∘ (X : σ → MvPolynomial σ k) = y from _root_.funext (aeval_X _)]

  let z (s) := Polynomial.C (y s) * Polynomial.X
  have hz : Polynomial.aeval (1 : k) ∘ z = y := by ext; simp [z]
  rw [← hz, ← hn, h, map_zero]
  ext; simp [z]

variable {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- A polynomial law vanishing at the origin and taking values in the kernel
of an anisotropic additive presentation vanishes identically. -/
theorem eq_zero_of_anisotropic_presentation {P : ι → Polynomial k}
    (hP : AnisotropicPresentation p P)
    (f : ∀ {A : Type u} [CommRing A] [Algebra k A], (σ → A) → ι → A)
    (hn : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (φ : A →ₐ[k] B) x, φ ∘ f x = f (φ ∘ x))
    (hz : f (0 : σ → k) = 0)
    (h : ∀ {A : Type u} [CommRing A] [Algebra k A] (x : σ → A),
      columnMap p hP.additive A (f x) = 0)
    {A : Type u} [CommRing A] [Algebra k A] (x : σ → A) : f x = 0 := by
  ext i
  refine eq_zero_of_based_paths (k := k) (fun x => f x i) (fun φ y => congrFun (hn φ y) i) ?_ x
  intro y hy
  exact congrFun (hP.eq_zero_of_columnMap_eq_zero _ (fun j => congrFun (by rw [hn, hy, hz] :
    Polynomial.aeval (0 : k) ∘ f y = 0) j) (h y)) i

end Rigidity

/-!
## A simultaneous Waring lemma

Over an infinite field take finitely many distinct nonconstant monomials,
none a p-th power. Evaluate them all on the same inputs. The resulting tuples
generate additively the whole product space. We need this also for arguments
in an algebra over the field.

We use univariate test paths to isolate a target coordinate with linear
coefficient nonzero. Filter out any interfering term of degree d at another
coordinate by laterally subtracting two scalings (parameter scaling and
input scaling). An interference can resist this only when its monomial is
literally the d-th power of the target monomial. Thus treat the larger
monomials first.
-/

section Waring

open Polynomial Finset Classical

variable {k σ ι : Type*} [Field k] [Fintype σ]

/-- Evaluate a monomial indexed by a multi-degree. -/
def evalMonomial {A : Type*} [CommRing A] (d : σ → ℕ) (x : σ → A) : A :=
  ∏ s, x s ^ d s

theorem evalMonomial_single {A : Type*} [CommRing A] (d : σ → ℕ) (s : σ) (a : A) :
    evalMonomial d (fun t => if t = s then a else 1) = a ^ d s := by
  rw [evalMonomial, prod_eq_single s]
  · simp
  · intro t _ h; simp [h]
  · simp

/-- Additive subgroup generated by simultaneous evaluations. -/
def monomialSpan (A : Type*) [CommRing A] (d : ι → σ → ℕ) : AddSubgroup (ι → A) :=
  AddSubgroup.closure (Set.range (fun x i => evalMonomial (d i) x))

section

variable {A B : Type*} [CommRing A] [CommRing B] {d : ι → σ → ℕ}

theorem evalMonomial_mem (x : σ → A) : (fun i => evalMonomial (d i) x) ∈ monomialSpan A d :=
  AddSubgroup.subset_closure ⟨_, rfl⟩

theorem monomialSpan_map (φ : A →+* B) {y : ι → A} (hy : y ∈ monomialSpan A d) :
    (fun i => φ (y i)) ∈ monomialSpan B d := by
  induction hy using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    simpa [evalMonomial] using evalMonomial_mem (d := d) (φ ∘ x)
  | zero => simp; exact (monomialSpan B d).zero_mem
  | add _ _ _ _ ih ij => simp; exact (monomialSpan B d).add_mem ih ij
  | neg _ _ ih => simp; exact (monomialSpan B d).neg_mem ih

theorem monomialSpan_mul (x : σ → A) {y} (hy : y ∈ monomialSpan A d) :
    (fun i => evalMonomial (d i) x * y i) ∈ monomialSpan A d := by
  induction hy using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨z, rfl⟩ := h
    simpa [evalMonomial, mul_pow, prod_mul_distrib] using evalMonomial_mem (d := d) (x*z)
  | zero => simp; exact (monomialSpan A d).zero_mem
  | add _ _ _ _ ih ij => simp [mul_add]; exact (monomialSpan A d).add_mem ih ij
  | neg _ _ ih => simp; exact (monomialSpan A d).neg_mem ih

end

private theorem coeff_scale (a : k) (f : k[X]) (n : ℕ) :
    ((eval₂RingHom C (C a * X)) f).coeff n = a ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g ih ig => rw [map_add, coeff_add, ih, ig, coeff_add, mul_add]
  | monomial m b =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, mul_pow,
      ← C_pow, coeff_C_mul, coeff_X_pow]
    split
    · subst n; simp [mul_comm]
    · simp

variable [Fintype ι] (d : ι → σ → ℕ)

/-- Find a path with nonzero linear term in the desired coordinate and no
other terms except possible interference from its higher powers. -/
private theorem waring_path [Infinite k] (i : ι) (t : σ) (ht : (d i t : k) ≠ 0) :
    ∃ f ∈ monomialSpan (Polynomial k) d, (f i).coeff 1 ≠ 0 ∧
      ∀ j n, (f j).coeff n ≠ 0 → ∀ s, d j s = n * d i s := by
  let supp (f : ι → k[X]) := univ.sigma (fun j => (f j).support)
  have start : ∃ N, ∃ f ∈ monomialSpan (Polynomial k) d, (f i).coeff 1 ≠ 0 ∧ (supp f).card = N := by
    refine ⟨_, _, evalMonomial_mem (fun u => if u = t then X + C 1 else 1), ?_, rfl⟩
    rw [evalMonomial_single, coeff_X_add_C_pow]
    simpa using ht
  obtain ⟨f, hf, hfi, hsize⟩ := Nat.find_spec start
  refine ⟨f, hf, hfi, ?_⟩
  intro j n hj s
  -- For a scalar a, subtract paths scaled (i) by dilating input s by
  -- a^n and (ii) dilating the path variable by a^{d_j(s)}.
  have key (a : k) : a ^ d j s = (a ^ n) ^ d i s := by
    by_contra h
    let g : ι → k[X] := fun l =>
      eval₂RingHom C (C (a ^ d j s) * X) (f l) -
        C ((a ^ n) ^ d l s) * f l
    have hg : g ∈ monomialSpan _ d := by
      refine (monomialSpan _ d).sub_mem (monomialSpan_map _ hf) ?_
      simpa only [evalMonomial_single, ← C_pow] using
        monomialSpan_mul (fun u => if u = s then C (a ^ n) else 1) hf
    have coeff (l r) : (g l).coeff r =
        ((a ^ d j s)^r - (a ^ n)^d l s) * (f l).coeff r := by
      rw [sub_mul, ← coeff_scale, ← coeff_C_mul, ← coeff_sub]
    have hi : (g i).coeff 1 ≠ 0 := by
      rw [coeff, pow_one]
      exact mul_ne_zero (sub_ne_zero.mpr h) hfi
    have hj0 : (g j).coeff n = 0 := by
      rw [coeff, ← pow_mul, Nat.mul_comm, pow_mul, sub_self, zero_mul]
    have ss : supp g ⊂ supp f := by
      constructor
      · rintro ⟨l, r⟩
        simp only [supp, mem_sigma, mem_univ, mem_support_iff, true_and, coeff]
        exact fun hn h0 => hn (by rw [h0, mul_zero])
      · intro e
        have := e (x := ⟨j, n⟩)
        simp [supp, mem_support_iff, hj, hj0] at this
    exact (not_le_of_gt ((card_lt_card ss).trans_eq hsize))
      (Nat.find_min' start ⟨g, hg, hi, rfl⟩)
  have : (X : k[X]) ^ d j s = X ^ (n * d i s) := by
    apply Polynomial.funext
    intro a
    simpa only [eval_pow, eval_X, pow_mul] using key a
  simpa using congrArg natDegree this

/-- Simultaneously evaluating finitely many distinct primitive monomials generates
the full additive group of tuples over every algebra. -/
theorem mem_monomialSpan [Infinite k] (hd : Function.Injective d)
    (hprim : ∀ i, ∃ t, (d i t : k) ≠ 0)
    {A : Type*} [CommRing A] (φ : k →+* A) (x : ι → A) :
    x ∈ monomialSpan A d := by
  let pulses (i : ι) := ∀ a : A, Pi.single i a ∈ monomialSpan A d
  have add (y : ι → A) (hy : ∀ j, ¬pulses j → y j = 0) : y ∈ monomialSpan A d := by
    rw [show y = ∑ j, Pi.single j (y j) by ext; simp [Finset.sum_apply, Pi.single_apply]]
    refine (monomialSpan A d).sum_mem fun j _ => ?_
    by_cases hj : pulses j
    · exact hj _
    · simp [hy j hj]
  refine add x (fun j hj => False.elim ?_)
  let bad := univ.filter fun i => ¬pulses i
  obtain ⟨i, hi, hmax⟩ := exists_maximalFor d bad ⟨j, by simp [bad, hj]⟩
  obtain ⟨t, ht⟩ := hprim i
  obtain ⟨f, hf, hcoef, hshape⟩ := waring_path d i t ht
  -- On bad coordinates, only the target coordinate and linear term can occur.
  have onlyBad (l) (hl : l ∈ bad) (n) (hn : (f l).coeff n ≠ 0) : l = i ∧ n = 1 := by
    have m := hshape _ _ hn
    have hn1 : 1 ≤ n := by
      by_contra! h
      obtain ⟨u, hu⟩ := hprim l
      simp [m, show n = 0 by omega] at hu
    have hil : d i ≤ d l := fun s => by
      simpa only [m, one_mul] using Nat.mul_le_mul_right (d i s) hn1
    have : i = l := hd (le_antisymm hil (hmax hl hil))
    subst l
    refine ⟨rfl, mul_right_cancel₀ (show d i t ≠ 0 from fun h => ht (by rw [h, Nat.cast_zero])) ?_⟩
    simpa using (m t).symm
  let c := (f i).coeff 1
  have hi' : f i = C c * X := by
    ext n
    rw [coeff_C_mul, coeff_X]
    by_cases h : n = 1
    · simp [h, c]
    · simp [Ne.symm h, show (f i).coeff n = 0 by
        by_contra hn; exact h (onlyBad i hi n hn).2]
  apply (mem_filter.mp hi).2
  intro a
  let ψ := eval₂RingHom φ (φ (c⁻¹) * a)
  have mem : (fun l => ψ (f l)) ∈ monomialSpan A d := monomialSpan_map ψ hf
  have err : (fun l => ψ (f l)) - Pi.single i a ∈ monomialSpan A d := by
    refine add _ (fun l hl => ?_)
    by_cases he : l = i
    · simp [he, hi', ψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (show c ≠ 0 from hcoef)]
    · have h0 : f l = 0 := by
        ext n
        rw [coeff_zero]
        by_contra hn
        exact he (onlyBad l (by simp [bad, hl]) n hn).1
      simp [he, h0]
  simpa using (monomialSpan A d).sub_mem mem err

end Waring

/-!
## Additive generators from primitive multi-degrees
-/

section Generators

open Finset Polynomial Classical

universe u v

variable {k : Type u} {σ : Type v} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Every nonzero multi-degree is a p-power times a primitive one. -/
private theorem exists_primitive_exponents (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (d : σ → ℕ) (hd : d ≠ 0) :
    ∃ e : ℕ, ∃ m : σ → ℕ, (∃ s, (m s : k) ≠ 0) ∧ ∀ s, d s = m s * p ^ e := by
  obtain ⟨t, ht⟩ : ∃ t, d t ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  clear hd
  induction d using (measure (fun d : σ → ℕ => d t)).wf.induction with
  | h d ih =>
    by_cases hprim : ∃ s, (d s : k) ≠ 0
    · exact ⟨0, d, hprim, by simp⟩
    push Not at hprim
    let m (s : σ) := d s / p
    have md (s : σ) : m s * p = d s :=
      Nat.div_mul_cancel ((CharP.cast_eq_zero_iff k p _).mp (hprim s))
    have hm : m t ≠ 0 := by
      intro h
      exact ht (by rw [← md, h, zero_mul])
    obtain ⟨e, b, hb, h⟩ := ih m (Nat.div_lt_self (Nat.pos_of_ne_zero ht)
      (Fact.out : p.Prime).one_lt) hm
    refine ⟨e+1, b, hb, fun s => ?_⟩
    rw [← md, h, pow_succ, mul_assoc]

/-- On each algebra, the values of `f` generate the same additive group as
the combined values of the polynomials `P i`. -/
def Presents (f : MvPolynomial σ k) {ι : Type v} (P : ι → k[X]) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra k A] (G : AddSubgroup A),
    (∀ x, MvPolynomial.aeval x f ∈ G) ↔ ∀ i y, aeval y (P i) ∈ G

variable [Infinite k]

theorem exists_presentation (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPolynomial σ k) (hf : MvPolynomial.constantCoeff f = 0) :
    ∃ (ι : Type v) (_ : Fintype ι) (P : ι → k[X]),
      (∀ i, IsAdditivePolynomial p (P i)) ∧ Presents f P := by
  let D := ↥f.support
  have hne (d : D) : (d.val : σ → ℕ) ≠ 0 := by
    have h0 : 0 ∉ f.support := by
      intro h
      exact MvPolynomial.mem_support_iff.mp h hf
    exact fun he => h0 ((Finsupp.ext (congrFun he) : d.val = 0) ▸ d.property)
  choose e m hm he using fun d => exists_primitive_exponents k p _ (hne d)
  let ι := ↥(univ.image m)
  let iof (d : D) : ι := ⟨m d, mem_image_of_mem _ (mem_univ _)⟩
  let c (d : D) := f.coeff d.val
  let P (i : ι) := ∑ d : {d // iof d = i}, C (c d.val) * X ^ p ^ e d.val
  have hP (i) : IsAdditivePolynomial p (P i) :=
    .sum (fun _ _ => (IsAdditivePolynomial.X_pow _ _).C_mul _)
  refine ⟨ι, inferInstance, P, hP, ?_⟩
  intro A _ _ G
  have formula (x : σ → A) : MvPolynomial.aeval x f =
      columnMap p hP A (fun i => evalMonomial i.val x) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← sum_attach]
    change (∑ _ : D, _) = _
    rw [← Fintype.sum_fiberwise iof]
    refine sum_congr rfl (fun i _ => ?_)
    change _ = aeval _ (∑ d : {d // iof d = i}, _)
    rw [map_sum]
    refine sum_congr rfl ?_
    rintro ⟨d, rfl⟩ _
    rw [map_mul, aeval_C, map_pow, aeval_X]
    congr 1
    change _ = evalMonomial (m d) x ^ p ^ e d
    rw [prod_subset (subset_univ _), evalMonomial, ← prod_pow]
    · exact prod_congr rfl (fun s _ => by rw [he d s, pow_mul])
    · intro s _ hs
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  constructor
  · intro h i y
    have hgen : monomialSpan A (fun i : ι => i.val) ≤ G.comap (columnMap p hP A) :=
      (AddSubgroup.closure_le _).mpr (by
        rintro _ ⟨x, rfl⟩
        exact AddSubgroup.mem_comap.mpr ((formula x) ▸ h x))
    rw [← columnMap_single hP i y]
    refine hgen (mem_monomialSpan (k := k) _ Subtype.val_injective ?_ (algebraMap k A) _)
    intro i
    obtain ⟨d, -, hd⟩ := mem_image.mp i.property
    rw [← hd]; exact hm d
  · intro h x
    rw [formula]
    exact G.sum_mem fun i _ => h i _

end Generators

/-!
## Straighten additive presentations

Minimize sum (degree + 1). An isotropic principal root would enable
a column shear lowering degree.
-/

section Shearing

open Finset Polynomial Classical

universe u v

variable {k : Type u} {σ ι : Type v} [Field k] [Fintype ι]
variable {f : MvPolynomial σ k} {P : ι → k[X]}

/-- A column shear does not change the generated subgroup. -/
theorem Presents.shear (h : Presents f P)
    (t : ι) (F : ι → k[X]) (a : k) (ha : a ≠ 0) (ht : F t = C a * X) :
    Presents f (Function.update P t (∑ i, (P i).comp (F i))) := by
  intro A _ _ G
  rw [h A G]
  constructor
  · intro h i x
    by_cases hi : i = t
    · subst i
      rw [Function.update_self, map_sum]
      apply G.sum_mem
      intro i _
      rw [aeval_comp]
      apply h
    · rw [Function.update_of_ne hi]
      apply h
  · intro h
    have other (i) (hi : i ≠ t) (x : A) : aeval x (P i) ∈ G := by
      have := h i x
      rwa [Function.update_of_ne hi] at this
    intro i x
    obtain rfl | hi := eq_or_ne t i
    · let y := algebraMap k A a⁻¹ * x
      have he : aeval y (F t) = x := by
        rw [ht, map_mul, aeval_C, aeval_X]
        dsimp [y]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

      have := h t y
      rw [Function.update_self, map_sum, ← add_sum_erase _ _ (mem_univ t),
        aeval_comp, he] at this
      exact (G.add_mem_cancel_right (G.sum_mem fun j hj => by
        rw [aeval_comp]; exact other j (ne_of_mem_erase hj) _)).mp this
    · exact other i (Ne.symm hi) x

private def totalDegree (P : ι → k[X]) : ℕ := ∑ i, ((P i).natDegree + 1)

variable {p : ℕ}

private theorem anisotropic_of_minimal [Fact p.Prime] [CharP k p]
    (hP : ∀ i, IsAdditivePolynomial p (P i)) (hh : Presents f P)
    (hmin : ∀ {ι' : Type v} [Fintype ι'] (P' : ι' → k[X]),
      (∀ i, IsAdditivePolynomial p (P' i)) → Presents f P' → totalDegree P ≤ totalDegree P') :
    AnisotropicPresentation p P := by
  have hne (t : ι) : P t ≠ 0 := by
    intro hzero
    let P' (i : {i // i ≠ t}) := P i.val
    have h' : Presents f P' := by
      intro A _ _ G
      rw [hh A G]
      constructor
      · exact fun h i => h i.val
      · intro h i
        by_cases hi : i = t
        · simp [hi, hzero]
        · exact h ⟨i, hi⟩
    refine not_lt_of_ge (hmin P' (fun i => hP i.val) h') ?_
    rw [totalDegree, totalDegree, Fintype.sum_eq_add_sum_subtype_ne _ t]
    exact Nat.lt_add_of_pos_left (Nat.succ_pos _)
  refine ⟨hP, hne, ?_⟩
  intro x hx
  by_contra hx0
  choose e he using fun i => (hP i).natDegree (hne i)
  have pos (i) := (hP i).natDegree_pos (hne i)
  obtain ⟨t, ht, hmax⟩ := exists_max_image {i | x i ≠ 0} e (by
    by_contra hn
    apply hx0
    ext i
    exact by_contra fun h => hn ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩)
  let F (i) := C (x i) * X ^ p ^ (e t - e i)
  let Q := ∑ i, (P i).comp (F i)
  have hdeg (i) (hi : x i ≠ 0) :
      (P i).natDegree * (F i).natDegree = (P t).natDegree := by
    have : e i ≤ e t := hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)
    dsimp [F]
    rw [natDegree_C_mul_X_pow _ _ hi, he, he, ← pow_add,
      Nat.add_sub_of_le this]
  have hlow : Q.natDegree < (P t).natDegree := by
    by_contra! hle
    suffices Q.coeff Q.natDegree = 0 by
      have : Q = 0 := by simpa using this
      simp [this, (pos t).ne'] at hle
    conv => lhs; arg 1; unfold Q
    rw [finsetSum_coeff]
    obtain heq | hlt := hle.eq_or_lt
    · rw [← heq, ← hx]
      apply sum_congr rfl
      intro i _
      by_cases hi : x i = 0
      · simp [F, hi, comp_zero, (hP i).eval_zero, zero_pow (pos i).ne']

      · have hF : (F i).natDegree ≠ 0 := by
          intro h
          exact (pos t).ne' (by rw [← hdeg i hi, h, mul_zero])
        rw [← hdeg i hi, coeff_comp_degree_mul_degree hF,
          show (F i).leadingCoeff = x i from leadingCoeff_C_mul_X_pow ..]
    · refine sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt ?_ hlt)
      rw [natDegree_comp]
      by_cases hi : x i = 0
      · simp [F, hi]
      · exact (hdeg i hi).le
  have hP' (i) : IsAdditivePolynomial p (Function.update P t Q i) := by
    by_cases hi : i = t
    · rw [hi, Function.update_self]
      exact IsAdditivePolynomial.sum fun i _ => (hP i).comp ((IsAdditivePolynomial.X_pow _ _).C_mul _)
    · rw [Function.update_of_ne hi]
      exact hP i
  refine not_lt_of_ge (hmin _ hP' (hh.shear t F _ (mem_filter.mp ht).2
    (by simp [F]))) ?_
  unfold totalDegree
  have ht' : (Function.update P t Q t).natDegree + 1 < (P t).natDegree + 1 := by
    simpa using hlow
  refine sum_lt_sum (fun i _ => ?_) ⟨t, mem_univ _, ht'⟩
  by_cases hi : i = t
  · subst i; exact ht'.le
  · rw [Function.update_of_ne hi]

/-- The subgroup generated by the values of a polynomial with zero constant term
can be presented by additive polynomials with anisotropic principal part. -/
theorem exists_anisotropicPresentation [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Fintype σ] (f : MvPolynomial σ k) (hf : MvPolynomial.constantCoeff f = 0) :
    ∃ (ι : Type v) (_ : Fintype ι) (P : ι → k[X]),
      AnisotropicPresentation p P ∧ Presents f P := by
  have h : ∃ n : ℕ, ∃ (ι : Type v) (_ : Fintype ι) (P : ι → k[X]),
      (∀ i, IsAdditivePolynomial p (P i)) ∧ Presents f P ∧ totalDegree P = n := by
    obtain ⟨ι, _, P, hP, hh⟩ := exists_presentation p f hf
    exact ⟨_, ι, inferInstance, P, hP, hh, rfl⟩
  obtain ⟨ι, _, P, hP, hh, hc⟩ := Nat.find_spec h
  refine ⟨ι, inferInstance, P, anisotropic_of_minimal hP hh ?_, hh⟩
  intro ι' _ P' hP' hh'
  rw [hc]
  exact Nat.find_min' h ⟨ι', inferInstance, P', hP', hh', rfl⟩

end Shearing

/-!
## Scalar extension

If a p-basis stays p-independent, linear independence survives taking p-th
powers. A linear functional therefore has a translate intertwining Frobenius
on both fields. Iterating this construction reduces a vanishing sum of leading
monomials over the extension to one over the base field.
-/

section ScalarExtension

open OAI.RingTheory.Frobenius

variable {p : ℕ} [Fact p.Prime]
variable {τ : Type*} [Finite τ]

namespace AnisotropicPresentation

variable {k L : Type*} [Field k] [CharP k p] [Field L] [Algebra k L]
variable {z : τ → k}

private theorem shift (hz : IsPBasis p z)
    (hz' : IsPIndependent p (algebraMap k L ∘ z)) (ℓ : L →ₗ[k] k) :
    ∃ m : L →ₗ[k] k, ∀ x : L, m (x ^ p) = ℓ x ^ p := by
  let b := Module.Free.chooseBasis k L
  have hb := linearIndependent_pow_of_isPIndependent hz.spanning hz' b.linearIndependent
  let c := Module.Basis.span hb
  obtain ⟨m, hm⟩ := (c.constr k (fun i => ℓ (b i) ^ p)).exists_extend
  have hmm (i) : m (b i ^ p) = ℓ (b i) ^ p := by
    have := LinearMap.congr_fun hm (c i)
    rw [c.constr_basis] at this
    simpa [c] using this
  have := charP_of_injective_algebraMap (algebraMap k L).injective p
  refine ⟨m, fun x => ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum ℓ, sum_pow_char, sum_pow_char, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, map_smul, hmm, map_smul, smul_pow]

private theorem shifts (hz : IsPBasis p z)
    (hz' : IsPIndependent p (algebraMap k L ∘ z)) (ℓ : L →ₗ[k] k) (r : ℕ) :
    ∃ m : L →ₗ[k] k, (∀ x : L, m (x ^ p ^ r) = ℓ x ^ p ^ r) ∧
      ∀ i ≤ r, ∀ x : L, ∃ y : k, m (x ^ p ^ i) = y ^ p ^ i := by
  induction r with
  | zero => exact ⟨ℓ, by simp⟩
  | succ r ih =>
    obtain ⟨m, hm, he⟩ := ih
    obtain ⟨m', h⟩ := shift hz hz' m
    refine ⟨m', fun x => by rw [pow_succ, pow_mul, pow_mul, h, hm], ?_⟩
    rintro (_|i) hi x
    · simp
    · obtain ⟨y, hy⟩ := he i (Nat.le_of_succ_le_succ hi) x
      exact ⟨y, by rw [pow_succ, pow_mul, pow_mul, h, hy]⟩

variable {σ : Type*} [Fintype σ] {P : σ → Polynomial k}

/-- Anisotropy persists when a p-basis remains p-independent. -/
theorem eq_zero_of_leading_sum_eq_zero (hP : AnisotropicPresentation p P) (hz : IsPBasis p z)
    (hz' : IsPIndependent p (algebraMap k L ∘ z)) (x : σ → L)
    (hx : ∑ i, (P i).leadingCoeff • x i ^ (P i).natDegree = 0) :
    x = 0 := by
  classical
  choose e he using fun i => (hP.additive i).natDegree (hP.ne_zero i)
  by_contra hn
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image {i | x i ≠ 0} e (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  refine (Finset.mem_filter.mp ht).2
    ((Module.forall_dual_apply_eq_zero_iff k (x t)).mp fun ℓ => ?_)
  obtain ⟨m, hm, hm'⟩ := shifts hz hz' ℓ (e t)
  have hh (i) : ∃ y : k, m (x i ^ (P i).natDegree) = y ^ (P i).natDegree := by
    by_cases hi : x i = 0
    · exact ⟨0, by simp [hi, (hP.natDegree_pos i).ne']⟩
    · rw [he]
      exact hm' _ (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) _
  choose y hy using hh
  have hy0 : y = 0 := by
    apply hP.anisotropic
    simpa only [map_sum, map_smul, hy, smul_eq_mul, map_zero] using congrArg m hx
  by_contra h
  apply pow_ne_zero (p ^ e t) h
  rw [← hm, ← he, hy, hy0, Pi.zero_apply, zero_pow (hP.natDegree_pos t).ne']

open Polynomial

theorem map_of_isPIndependent (hP : AnisotropicPresentation p P) (hz : IsPBasis p z)
    (hz' : IsPIndependent p (algebraMap k L ∘ z)) :
    AnisotropicPresentation p (fun i => (P i).map (algebraMap k L)) := by
  refine ⟨fun i => (hP.additive i).map _, fun i => ?_,
    fun x hx => hP.eq_zero_of_leading_sum_eq_zero hz hz' x ?_⟩
  · simpa using hP.ne_zero i
  · simpa [Algebra.smul_def] using hx

end AnisotropicPresentation

end ScalarExtension

end OAI.RingTheory.AdditivePolynomial
