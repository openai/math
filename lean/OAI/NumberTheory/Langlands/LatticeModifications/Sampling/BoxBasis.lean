module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring

/-!
# Box basis

For equations in distinct variables of the form `X_i^n = lower total degree`,
the quotient has the expected monomial basis over any base. Used for the elementary
torus projection proof of Paper 4 sampling.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BoxBasis

open MvPolynomial Module

variable {R σ : Type*} [CommRing R] [Fintype σ]
  (n : ℕ) (f : σ → MvPolynomial σ R)

private def rem (d : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d i % n

/-- Triangular replacement for the `d`th monomial. -/
private def term (d : σ →₀ ℕ) : MvPolynomial σ R :=
  (∏ i, f i ^ (d i / n)) * monomial (rem n d) 1

private lemma rem_apply (d : σ →₀ ℕ) (i) : rem n d i = d i % n := by
  simp [rem]

private lemma term_box (d : σ →₀ ℕ) (hd : ∀ i, d i < n) :
    term n f d = monomial d 1 := by
  have h : rem n d = d := by ext i; simp [rem_apply, Nat.mod_eq_of_lt (hd i)]
  simp [term, h, Nat.div_eq_of_lt (hd _)]

private lemma term_add (hn : 0 < n) (d : σ →₀ ℕ) (i) :
    term n f (d + Finsupp.single i n) = f i * term n f d := by
  classical
  have hrem : rem n (d + Finsupp.single i n) = rem n d := by
    ext j
    obtain rfl | h := eq_or_ne i j <;> simp_all [rem_apply]
  have hdiv (j) : (d + Finsupp.single i n) j / n =
      (if i = j then 1 else 0) + d j / n := by
    obtain rfl | h := eq_or_ne i j
    · simp [Nat.add_div_right _ hn]; omega
    · simp [h]
  unfold term
  simp_rw [hrem, hdiv, pow_add, pow_ite, pow_one, pow_zero]
  rw [Finset.prod_mul_distrib]
  simp [mul_assoc]


variable (hn : 0 < n) (hf : ∀ i, (f i - X i ^ n).totalDegree < n)
include hn hf

private lemma lower (d : σ →₀ ℕ) :
    term n f d = monomial d 1 ∨ (term n f d - monomial d 1).totalDegree < d.degree := by
  induction d using (measure fun e : σ →₀ ℕ => e.degree).wf.induction with
  | h d ih =>
  by_cases hd : ∀ i, d i < n
  · exact .inl (term_box _ _ _ hd)
  obtain ⟨i, hi⟩ := not_forall.mp hd
  obtain ⟨d, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (not_lt.mp hi))
  specialize ih d (by change d.degree < (Finsupp.single i n + d).degree; simpa)
  right
  rw [add_comm, term_add _ _ hn]
  have key : monomial (d + Finsupp.single i n) (1:R) = X i ^ n * monomial d 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm]
  rw [key, show f i * term n f d - X i ^ n * monomial d 1 =
    (f i - X i ^ n) * term n f d + X i ^ n * (term n f d - monomial d 1) from by ring,
    map_add, Finsupp.degree_single, add_comm d.degree]
  apply lt_of_le_of_lt (totalDegree_add _ _)
  rw [max_lt_iff]
  constructor
  · apply lt_of_le_of_lt (totalDegree_mul _ _)
    apply add_lt_add_of_lt_of_le (hf i)
    rw [← sub_add_cancel (term n f d) (monomial d 1)]
    exact (totalDegree_add _ _).trans <| max_le
      (ih.elim (fun h => by simp [h]) le_of_lt) (totalDegree_monomial_le _ _)
  · rcases ih with ih | ih
    · simp [ih]; omega
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    apply add_lt_add_of_le_of_lt _ ih
    rw [X_pow_eq_monomial]
    simpa using totalDegree_monomial_le (Finsupp.single i n) (1:R)

private lemma term_li : LinearIndependent R (term n f) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg e he
  by_contra he'
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image (s.filter (fun d => g d ≠ 0))
    (fun d => d.degree) ⟨e, Finset.mem_filter.mpr ⟨he,he'⟩⟩
  obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
  apply hd'
  calc
    g d = ∑ i ∈ s, g i * (monomial i (1:R)).coeff d := by simp [coeff_monomial,hd]
    _ = (∑ i ∈ s, g i • term n f i).coeff d := by
      rw [coeff_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_smul, smul_eq_mul]
      by_cases h : g i = 0
      · simp [h]
      rcases lower n f hn hf i with h'|h'
      · rw [h']
      have heq : (term n f i - monomial i 1).coeff d = 0 :=
        coeff_eq_zero_of_totalDegree_lt (h'.trans_le (hdmax i (Finset.mem_filter.mpr ⟨hi,h⟩)))
      rw [coeff_sub, sub_eq_zero] at heq
      rw [heq]
    _ = 0 := by rw [hg, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma span : ⊤ ≤ Submodule.span R (Set.range (term n f)) := by
  let M := Submodule.span R (Set.range (term n f))
  have aux (p : MvPolynomial σ R)
      (hp : ∀ d ∈ p.support, monomial d 1 ∈ M) : p ∈ M := by
    rw [p.as_sum]
    refine M.sum_mem fun d hd => ?_
    simpa only [← map_smul, smul_eq_mul, mul_one] using M.smul_mem (p.coeff d) (hp d hd)
  suffices h : ∀ d, monomial d 1 ∈ M from fun p _ => aux p fun d _ => h d
  intro d
  induction d using (measure fun e : σ →₀ ℕ => e.degree).wf.induction with
  | h d ih =>
  have hmem : term n f d ∈ M := Submodule.subset_span ⟨_,rfl⟩
  rcases lower n f hn hf d with h|h
  · rwa [← h]
  have := aux (term n f d - monomial d 1) (fun b hb => ih b ((le_totalDegree hb).trans_lt h))
  simpa using M.sub_mem hmem this

private noncomputable def termBasis : Basis (σ →₀ ℕ) R (MvPolynomial σ R) :=
  Basis.mk (term_li n f hn hf) (span n f hn hf)

private lemma termBasis_coe : ⇑(termBasis n f hn hf) = term n f := Basis.coe_mk _ _

private lemma coord_zero (d : σ →₀ ℕ) (hd : ∀ i, d i < n) {p : MvPolynomial σ R}
    (hp : p ∈ Ideal.span (Set.range f)) :
    (termBasis n f hn hf).coord d p = 0 := by
  classical
  let b := termBasis n f hn hf
  have hb : ⇑b = term n f := termBasis_coe ..
  obtain ⟨g,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : b.coord d ∘ₗ LinearMap.mul R _ (f i) = 0 := by
    apply b.ext
    intro e
    change b.coord d (f i * b e) = 0
    have hne : e + Finsupp.single i n ≠ d := by
      rintro rfl
      specialize hd i
      simp at hd
    rw [hb, ← term_add _ _ hn, ← hb, Basis.coord_apply, b.repr_self]
    simp [hne]
  rw [mul_comm]
  exact DFunLike.congr_fun h (g i)

omit hn hf in
/-- Exponent vector of a box monomial. -/
def exponent (e : σ → Fin n) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e i

omit hn hf in
lemma exponent_apply (e : σ → Fin n) (i : σ) :
    exponent n e i = e i := by simp [exponent]

omit hn hf in
lemma exponent_injective : Function.Injective (exponent n (σ := σ)) := by
  intro e e' he
  funext i
  apply Fin.ext
  rw [← exponent_apply, ← exponent_apply, he]

local notation "I" => Ideal.span (Set.range f)
local notation "π" => Ideal.Quotient.mkₐ R I

lemma spans : ⊤ ≤ Submodule.span R (Set.range (fun e => π (monomial (exponent n e) 1))) := by
  let M := Submodule.span R (Set.range (fun e => π (monomial (exponent n e) 1)))
  suffices h : Submodule.span R (Set.range (term n f)) ≤ M.comap (π).toLinearMap by
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact h (span n f hn hf (show p ∈ (⊤ : Submodule R _) from trivial))
  rw [Submodule.span_le]
  rintro _ ⟨d,rfl⟩
  change π (term n f d) ∈ M
  by_cases h : ∀ i, d i < n
  · rw [term_box _ _ _ h]
    let e : σ → Fin n := fun i => ⟨d i,h i⟩
    have : d = exponent n e := by ext; simp [exponent_apply, e]
    rw [this]
    exact Submodule.subset_span ⟨_,rfl⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨d,rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (not_lt.mp hi))
  have hπ : π (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  rw [add_comm, term_add _ _ hn, map_mul, hπ, zero_mul]
  exact M.zero_mem

lemma lin : LinearIndependent R (fun e => π (monomial (exponent n e) 1)) := by
  classical
  let b := termBasis n f hn hf
  have hb : ⇑b = term n f := termBasis_coe ..
  have hlt e (i : σ) : exponent n e i < n := by rw [exponent_apply]; exact (e i).isLt
  rw [linearIndependent_iff']
  intro s g hg d hd
  have he : ∑ e ∈ s, g e • b (exponent n e) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (∑ e ∈ s, g e • b (exponent n e)) = 0
    simpa only [map_sum, map_smul, hb, term_box _ _ _ (hlt _)] using hg
  have hz : b.coord (exponent n d) (∑ e ∈ s, g e • b (exponent n e)) = 0 :=
    coord_zero _ _ _ _ _ (hlt d) he
  simpa [map_sum, Basis.coord_apply, Finsupp.single_apply,
    (exponent_injective n).eq_iff, hd] using hz

/-- Box monomial basis after quotient. -/
def basis : Basis (σ → Fin n) R (MvPolynomial σ R ⧸ I) :=
  Basis.mk (lin n f hn hf) (spans n f hn hf)

lemma basis_apply (e : σ → Fin n) :
    basis n f hn hf e = π (monomial (exponent n e) 1) := by
  rw [basis, Basis.coe_mk]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BoxBasis
