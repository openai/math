module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Degree bound interface and Hilbert polynomials
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

section Dense

variable {σ τ K : Type} [Field K]

/-- Ideal generated in degree ≤ d (not necessarily homogeneous). -/
def Generated (I : Ideal (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∃ s : Set (MvPolynomial σ K), Ideal.span s = I ∧ ∀ p ∈ s, p.totalDegree ≤ d

/-- A finite set of polynomials has bounded card and degree. -/
def Bounded (G : Finset (MvPolynomial σ K)) (d : ℕ) : Prop :=
  G.card ≤ d ∧ ∀ p ∈ G, p.totalDegree ≤ d

/-- Uniform fixed-variable polynomial bounds for Gröbner bases,
contraction, and substitution of fractions over a base locus. -/
structure DenseBounds : Prop where
  basis (n : ℕ) : ∃ N : ℕ,
    ∀ {σ K : Type} [Field K] [Finite σ], Nat.card σ ≤ n →
    ∀ {I : Ideal (MvPolynomial σ K)} {d}, Generated I d →
    ∀ m, Bounded (rgb m I) ((d+2)^N)
  contraction (n : ℕ) : ∃ N : ℕ,
    ∀ {σ τ K : Type} [Field K] [Finite σ], Nat.card σ ≤ n →
    ∀ {I : Ideal (MvPolynomial σ K)} {d}, Generated I d →
    ∀ f : τ → σ, Function.Injective f →
      Generated (I.comap (rename f)) ((d+2)^N)
  fractions (n : ℕ) : ∃ N : ℕ,
    ∀ {σ τ K L : Type} [Field K] [Field L] [Algebra K L]
      [Finite σ] [Finite τ], Nat.card σ ≤ n → Nat.card τ ≤ n →
    ∀ {x : σ → L} {y : τ → L} {d},
      Generated (rel K x) d →
      (∀ j : τ, ∃ p q : MvPolynomial σ K,
        p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧
          aeval x q ≠ 0 ∧ y j = aeval x p / aeval x q) →
      ∀ m, Bounded (rgb m (rel K y)) ((d+2)^N)

end Dense

open Filter

variable {σ A : Type*}

variable (K : Type*) [Field K] [CommRing A] [Algebra K A]

def productsLe (y : σ → A) (d : ℕ) : Submodule K A :=
  Submodule.span K (insert 1 (Set.range y)) ^ d

def hilbert (y : σ → A) (d : ℕ) : ℕ :=
  Module.finrank K (productsLe K y d)

/-- Hilbert polynomial of the projective closure. -/
def IsHilbertPoly (y : σ → A) (p : Polynomial ℚ) : Prop :=
  ∀ᶠ d : ℕ in atTop, p.eval (d : ℚ) = (hilbert K y d : ℚ)

/-- Degree of the projective closure, read off from its Hilbert polynomial. -/
def projectiveDegree (p : Polynomial ℚ) : ℚ :=
  p.natDegree.factorial * p.leadingCoeff

def IsBasisLe (y : σ → A) (d : ℕ) (s : Finset (σ →₀ ℕ)) : Prop :=
  (∀ i ∈ s, i.degree ≤ d) ∧ LinearIndepOn K (mpow y) s ∧
    Submodule.span K (mpow y '' s) = productsLe K y d

structure HilbertExists : Prop where
  algebra {K σ A : Type} [Field K] [Finite σ] [CommRing A] [Algebra K A]
      [Nontrivial A] (y : σ → A) :
    ∃ p : Polynomial ℚ, IsHilbertPoly K y p ∧ p ≠ 0 ∧
      Algebra.trdeg K (Algebra.adjoin K (Set.range y)) = p.natDegree ∧
      ∃ e : ℕ, 0 < e ∧ projectiveDegree p = e
  field {K σ L : Type} [Field K] [Finite σ] [Field L] [Algebra K L] (y : σ → L) :
    ∃ p : Polynomial ℚ, IsHilbertPoly K y p ∧ p ≠ 0 ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = p.natDegree ∧
      ∃ e : ℕ, 0 < e ∧ projectiveDegree p = e

theorem IsHilbertPoly.unique {y : σ → A} {p q : Polynomial ℚ}
    (hp : IsHilbertPoly K y p) (hq : IsHilbertPoly K y q) : p = q := by
  obtain ⟨d, h⟩ := eventually_atTop.1 (hp.and hq)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun i => (↑(d+i) : ℚ))
    (Nat.cast_injective.comp (add_right_injective d))).mono
  rintro _ ⟨i, rfl⟩
  have := h (d+i) le_self_add
  exact this.1.trans this.2.symm

def products (y : σ → A) (d : ℕ) : Submodule K A :=
  Submodule.span K (Set.range y) ^ d

theorem map_homogeneous (y : σ → A) (d : ℕ) :
    (homogeneousSubmodule σ K d).map (aeval y).toLinearMap =
      products K y d := by
  simp [← homogeneousSubmodule_one_pow K d, Submodule.map_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp,
    Function.comp_def, products]

theorem productsLe_eq (y : σ → A) (d : ℕ) :
    productsLe K y d = products K (fun i : Option σ => i.elim 1 y) d := by
  rw [productsLe, products]
  have he : Set.range (fun i : Option σ => i.elim 1 y) = insert 1 (Set.range y) := by
    ext x
    simp [Option.exists, eq_comm]
  rw [he]

theorem homogeneous_eq_restrict (d : ℕ) :
    homogeneousSubmodule σ K d = restrictSupport K {e | e.degree = d} := by
  ext p
  rw [mem_restrictSupport_iff, mem_homogeneousSubmodule, IsHomogeneous,
    IsWeightedHomogeneous]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, mem_support_iff,
    Finsupp.degree_eq_weight_one]
  rfl

theorem products_span (y : σ → A) (d : ℕ) :
    products K y d = Submodule.span K (mpow y '' {e | e.degree = d}) := by
  rw [← map_homogeneous, span_mpow_eq, homogeneous_eq_restrict]

theorem mpow_mapDomain {τ : Type*} (x : σ → A) (f : τ → σ) (e : τ →₀ ℕ) :
    mpow x (e.mapDomain f) = mpow (x ∘ f) e := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [Finsupp.mapDomain_add, mpow_add, ha, hb, mpow_add]
  | single => simp

theorem optionElim_eq (e : σ →₀ ℕ) (n) :
    e.optionElim n = Finsupp.single none n + e.mapDomain some := by
  classical
  ext (_ | i)
  · rw [Finsupp.optionElim_apply_none, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range]
    · simp
    · simp
  · rw [Finsupp.optionElim_apply_some, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    simp

theorem degree_optionElim (e : σ →₀ ℕ) (n) :
    (e.optionElim n).degree = n + e.degree := by
  rw [optionElim_eq, map_add, Finsupp.degree_single, Finsupp.degree_mapDomain]

theorem degree_some (e : Option σ →₀ ℕ) :
    e none + e.some.degree = e.degree := by
  rw [← degree_optionElim, Finsupp.optionElim_some]

theorem mpow_elim (x : σ → A) (a : A) (e : Option σ →₀ ℕ) :
    mpow (fun i => i.elim a x) e = a ^ (e none) * mpow x e.some := by
  conv => lhs; rw [← Finsupp.optionElim_some e, optionElim_eq]
  rw [mpow_add, mpow_single, mpow_mapDomain]
  rfl

theorem productsLe_span (y : σ → A) (d : ℕ) :
    productsLe K y d = Submodule.span K (mpow y '' {e | e.degree ≤ d}) := by
  rw [productsLe_eq, products_span]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨e, (he : e.degree = d), rfl⟩
    rw [mpow_elim, one_pow, one_mul]
    exact ⟨e.some, (by show e.some.degree ≤ d; have := degree_some e; omega), rfl⟩
  · rintro _ ⟨e, (he : e.degree ≤ d), rfl⟩
    exact ⟨e.optionElim (d-e.degree), by simp [degree_optionElim, he], by simp [mpow_elim]⟩

theorem map_restrict (y : σ → A) (d : ℕ) :
    (restrictTotalDegree σ K d).map (aeval y).toLinearMap =
      productsLe K y d := by
  rw [productsLe_span, span_mpow_eq]; rfl

instance [Finite σ] (y : σ → A) (d : ℕ) : Module.Finite K (products K y d) := by
  rw [products_span]
  exact Module.Finite.span_of_finite _ ((Finsupp.finite_of_degree_eq d).image _)

instance [Finite σ] (y : σ → A) (d : ℕ) : Module.Finite K (productsLe K y d) := by
  rw [productsLe_eq]; infer_instance

variable {K}

theorem IsBasisLe.card {y : σ → A} {d} {s} (h : IsBasisLe K y d s) :
    s.card = hilbert K y d := by
  rw [hilbert, ← h.2.2]
  rw [Set.image_eq_range]
  simpa using (finrank_span_eq_card h.2.1).symm

def stdThrough [Finite σ] (m : MonOrd σ) (I : Ideal (MvPolynomial σ K))
    (d : ℕ) : Finset (σ →₀ ℕ) :=
  Set.Finite.toFinset ((Finsupp.finite_of_degree_le d).inter_of_left (standard m I))

@[simp]
theorem mem_stdThrough [Finite σ] {m : MonOrd σ} {I : Ideal (MvPolynomial σ K)}
    {e : σ →₀ ℕ} {d : ℕ} :
    e ∈ stdThrough m I d ↔ e.degree ≤ d ∧ e ∈ standard m I := by
  simp [stdThrough]

theorem graded.isBasisLe [Finite σ] {m : MonOrd σ} (h : graded m)
    (y : σ → A) (d : ℕ) :
    IsBasisLe K y d (stdThrough m (rel K y) d) := by
  refine ⟨fun _ he => (mem_stdThrough.mp he).1, (li_mpow_standard y m).mono
    (fun _ he => (mem_stdThrough.mp he).2), ?_⟩
  rw [productsLe_span]
  refine le_antisymm (Submodule.span_mono (Set.image_mono fun _ he =>
    (mem_stdThrough.mp he).1)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨e, he, rfl⟩
  by_cases hn : e ∈ initial m (rel K y)
  · apply Submodule.span_mono _ (mpow_mem_span_smaller_standard y hn)
    exact Set.image_mono fun e' he' =>
      mem_stdThrough.mpr ⟨(h he'.1.le).trans he, he'.2⟩
  · exact Submodule.subset_span ⟨_, mem_stdThrough.mpr ⟨he, hn⟩, rfl⟩

theorem exists_graded (σ : Type*) [Finite σ] : ∃ m : MonOrd σ, graded m := by
  let : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  exact ⟨_, degLex_graded⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Groebner
