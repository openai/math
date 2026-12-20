module

public import OAI.NumberTheory.ShaAV.AG.CI.Trace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Macaulay-type homogeneous bound

Here the crude linear-in-degree estimate suffices (we use the maximum of
the degrees rather than the individual ones). There is no dependence on
the number of generators. This will give spanning and interpolation
statements in high degree without needing to compute cohomology.

We give an elementary proof via diagonal determinants. Let homogeneous
generators in `k[Y]` of degrees at most `D` cut out at most the origin. They
generate `Yᵢ^(n+1)` for some large `n`, with homogeneous coefficients of
degrees at least `n+1-D`. Extend coefficients to the quotient ring by
the ideal and denote the universal point there by `x`. Each of the
generators is a combination of `(Yⱼ - xⱼ)`. Thus the column of the
`Yᵢ^(n+1)` is the product of a matrix (entries vanishing to order at
least `n+1-D`) with this difference column. In high degrees evaluation
at `x` vanishes by extracting coefficients against the determinant
(`eval_eq_zero`).
-/

@[expose] public section
noncomputable section

namespace SAV.CI

open MvPolynomial

variable {σ ι R k : Type*} [CommRing R] [Field k]


/-- Use homogeneous generators of an ideal in a fixed degree. -/
@[elab_as_elim]
lemma hom_induction {f : ι → MvPolynomial σ R} {d : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous m) (hm : p ∈ Ideal.span (Set.range f))
    {P : MvPolynomial σ R → Prop}
    (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hterm : ∀ i n q, n + d i = m → q.IsHomogeneous n → P (q * f i)) : P p := by
  suffices aux : ∀ q, P (homogeneousComponent m (q * p)) by
    simpa [homogeneousComponent_eq_self hp] using aux 1
  clear hp
  change p ∈ Submodule.span _ _ at hm
  induction hm using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i, rfl⟩ := h
    intro q
    induction q using MvPolynomial.induction_on' with
    | add q r a b =>
      rw [add_mul, map_add]
      exact hadd _ _ a b
    | monomial s r =>
      have h := isHomogeneous_monomial r (show s.degree = _ from rfl)
      rw [homogeneousComponent_of_mem (h.mul (hf i))]
      split
      · exact hterm i _ _ (Eq.symm ‹_›) h
      · exact h0
  | zero => intro q; simpa using h0
  | add _ _ _ _ a b =>
    intro q
    rw [mul_add, map_add]
    exact hadd _ _ (a q) (b q)
  | smul r x _ hx =>
    intro q
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

variable [Fintype σ]

omit [Fintype σ] in
lemma mem_order {p : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : n ≤ m) : p ∈ idealOfVars σ R ^ n := by
  rw [mem_pow_idealOfVars_iff']
  exact fun _ hs => hp.coeff_eq_zero (hs.trans_le h).ne

lemma eval_zero_decomp {x : σ → R} {p : MvPolynomial σ R} (h : eval x p = 0) :
    ∃ v : σ → MvPolynomial σ R, v ⬝ᵥ (X - C ∘ x) = p := by
  let I : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (X - C ∘ x))
  suffices hp : p ∈ I from (Submodule.mem_span_range_iff_exists_fun _).mp hp
  let q := Ideal.Quotient.mk I
  have he : q = q.comp (C.comp (eval x)) := by
    ext
    · simp
    · rw [RingHom.comp_apply, RingHom.comp_apply, eval_X, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [he, RingHom.comp_apply, RingHom.comp_apply, h, map_zero, map_zero]

private lemma row {A : Type*} [CommRing A]
    {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (g : R →+* A) (x : σ → A) (hx : ∀ i, eval x (map g (f i)) = 0)
    {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (hm : p ∈ Ideal.span (Set.range f)) :
    ∃ v : σ → MvPolynomial σ A, v ⬝ᵥ (X - C ∘ x) = map g p ∧
      ∀ i, v i ∈ idealOfVars σ A ^ (n - D) := by
  refine hom_induction hf hp hm ⟨0, by simp⟩ ?_ ?_
  · rintro _ _ ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    refine ⟨v+w, by rw [add_dotProduct, hv, hw, map_add], fun i => ?_⟩
    exact add_mem (h i) (h' i)
  · intro j m q he hq
    obtain ⟨v, hv⟩ := eval_zero_decomp (hx j)
    refine ⟨map g q • v, by rw [smul_dotProduct, hv, smul_eq_mul, map_mul], fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (mem_order (hq.map _) (by have := hd j; omega))

/-- Homogeneous ideal generation above a linear bound. -/
lemma macaulay_mem_of_pow {f : ι → MvPolynomial σ R} {d : ι → ℕ} {D n m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ i : σ, X i ^ (n + 1) ∈ Ideal.span (Set.range f))
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span (Set.range f))
  let g := q.comp C
  let x := q ∘ X
  have he (u) : eval x (map g u) = q u := by
    induction u using MvPolynomial.induction_on with
    | C r => simp [g]
    | add _ _ a b => rw [map_add, eval_add, a, b, map_add]
    | mul_X _ i a => rw [map_mul, map_X, eval_mul, a, eval_X, map_mul]; rfl
  have hx (j) : eval x (map g (f j)) = 0 := by
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
  choose M hM hdeg using fun i => row hf hd g x hx (isHomogeneous_X_pow _ _) (hz i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [← he]
  refine eval_eq_zero (n := n) (M := Matrix.of M) (fun i => ?_) hdeg ?_
    (mem_order (hp.map _) le_rfl)
  · have hi := hM i
    rw [map_pow, map_X] at hi
    exact hi
  · have h : n ≤ D - 1 + (n + 1 - D) := by omega
    have hh := Nat.mul_le_mul_left (Fintype.card σ) h
    rw [mul_add, mul_comm _ (_ + 1 - _)] at hh
    omega

variable [IsAlgClosed k]

lemma macaulay_mem {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * (D - 1) < m)
    {p : MvPolynomial σ k} (hp : p.IsHomogeneous m) :
    p ∈ Ideal.span (Set.range f) := by
  have hv (i : σ) : ∃ n : ℕ, X i ^ n ∈ Ideal.span (Set.range f) := by
    rw [← Ideal.mem_radical_iff, ← vanishingIdeal_zeroLocus_eq_radical (K := k),
      mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_X]
    have he : x = 0 := hz x fun j => by
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hx _ (Ideal.subset_span ⟨_,rfl⟩)
    simp [he]
  choose r hr using hv
  refine macaulay_mem_of_pow (n := Finset.univ.sup r) hf hd (fun i => ?_) hm hp
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le
    ((Finset.le_sup (f := r) (Finset.mem_univ i)).trans (Nat.le_add_right _ 1))
  rw [ha, pow_add]
  exact Ideal.mul_mem_right _ _ (hr i)

/-- Linear degree bound for empty projective zero locus, in linear span form. -/
lemma macaulay {f : ι → MvPolynomial σ k} {d : ι → ℕ} {D m : ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, d i ≤ D)
    (hz : ∀ x, (∀ i, eval x (f i) = 0) → x = 0)
    (hm : Fintype.card σ * D < m) :
    homogeneousSubmodule σ k m ≤ Submodule.span k
      {p | ∃ (i : ι) (q : MvPolynomial σ k), q.IsHomogeneous (m - d i) ∧ q * f i = p} := by
  intro p hp
  have hb : Fintype.card σ * (D - 1) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm
  refine hom_induction hf hp (macaulay_mem hf hd hz hb hp)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro i n q hn hq
  exact Submodule.subset_span ⟨i, q, (by rwa [← hn, Nat.add_sub_cancel]), rfl⟩

end SAV.CI
