module

public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Polynomial moments on GL

Every polynomial of total degree at most d (in matrix and inverse entries)
can be read off linearly from a single tensor construction depending on d.
The linearization is integral, for use with Galois orbits and reduction.

* `Moment n`: a package with a tensor expression and a vector of polynomials;
  `Works` expresses the required compatibility.
* `Moment.full l d`: moment for degree d, given a list enumerating indices;
  see `works_full`, `span_full`.
* `exists_coeff_poly`: consequence, realizing a polynomial as a matrix
  coefficient of the tensor construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open MvPolynomial

section Degree

variable {σ : Type*} {R : Type*} [CommSemiring R]

/-- If a submodule contains variables and one, its powers contain
all polynomials through the corresponding degree. -/
lemma restrictTotalDegree_le_pow {S : Submodule R (MvPolynomial σ R)}
    (hX : ∀ i, X i ∈ S) (h1 : (1 : MvPolynomial σ R) ∈ S) (d : ℕ) :
    restrictTotalDegree σ R d ≤ S ^ d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [p.as_sum]
  refine sum_mem fun i hi => ?_
  rw [monomial_eq, ← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply pow_le_pow_right' (Submodule.one_le.mpr h1) ((le_totalDegree hi).trans hp)
  unfold Finsupp.prod Finsupp.sum
  induction i.support using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, pow_add]
    exact Submodule.mul_mem_mul (S.pow_mem_pow (hX x) _) ih

lemma pow_le_restrictTotalDegree {S : Submodule R (MvPolynomial σ R)}
    (h : S ≤ restrictTotalDegree σ R 1) (d : ℕ) :
    S ^ d ≤ restrictTotalDegree σ R d := by
  induction d with
  | zero => simp [Submodule.one_le, mem_restrictTotalDegree]
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul x y).trans (Nat.add_le_add
      ((mem_restrictTotalDegree ..).mp (ih hx)) ((mem_restrictTotalDegree ..).mp (h hy)))

lemma restrictTotalDegree_eq_span_pow (d : ℕ) :
    restrictTotalDegree σ R d =
      Submodule.span R (insert 1 (Set.range (X (σ := σ)))) ^ d := by
  refine le_antisymm (restrictTotalDegree_le_pow
    (fun i => Submodule.subset_span (Or.inr (Set.mem_range_self i)))
    (Submodule.subset_span (Set.mem_insert ..)) d)
    (pow_le_restrictTotalDegree (Submodule.span_le.mpr ?_) d)
  rintro x (rfl | ⟨i, rfl⟩)
  · exact (mem_restrictTotalDegree ..).mpr (by simp)
  · rcases subsingleton_or_nontrivial R with h | h
    · erw [Subsingleton.elim (X (R := R) i) 0]
      exact Submodule.zero_mem _
    · exact (mem_restrictTotalDegree ..).mpr (by simp)

lemma restrictTotalDegree_mul (i j : ℕ) :
    restrictTotalDegree σ R i * restrictTotalDegree σ R j =
      restrictTotalDegree σ R (i + j) := by
  rw [restrictTotalDegree_eq_span_pow, restrictTotalDegree_eq_span_pow,
    restrictTotalDegree_eq_span_pow, pow_add]

end Degree

open Matrix

/-- Data for a polynomial moment. The vector `p` is designed so that its evaluation
at `g` belongs to a single orbit (of `input` in the representation `e`), see
`Moment.Works`. -/
structure Moment (n : Type) [DecidableEq n] [Fintype n] where
  e : TensorExpr
  p : e.idx n → MvPolynomial (Bool × n × n) ℤ

variable {n : Type} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

namespace Moment

variable (μ ν : Moment n)

abbrev idx := μ.e.idx n

/-- Moment vector. -/
def value (g : GL n R) : μ.idx → R :=
  fun i => aeval (glEntries g) (μ.p i)

lemma value_map (f : R →+* S) (g : GL n R) :
    μ.value (GeneralLinearGroup.map f g) = f ∘ μ.value g :=
  funext fun i => aeval_glEntries_map_int f g (μ.p i)

/-- Input vector; the value at 1. -/
def input : μ.idx → ℤ := μ.value 1

lemma value_one : μ.value (1 : GL n R) = fun i => (μ.input i : R) := by
  have h := μ.value_map (Int.castRingHom R) 1
  rw [_root_.map_one] at h
  exact h

/-- Orbit manifestation of the moment. -/
def Works (g : GL n R) : Prop :=
  (μ.e.eval g).val *ᵥ μ.value 1 = μ.value g

lemma Works.input_eq {μ : Moment n} {g : GL n R} (h : μ.Works g) :
    (μ.e.eval g).val *ᵥ (fun i => (μ.input i : R)) = μ.value g := by
  rw [← value_one]
  exact h

/-- Moment polynomials over an arbitrary ring. -/
def poly (T : Type*) [CommRing T] : μ.idx → MvPolynomial (Bool × n × n) T :=
  fun i => MvPolynomial.map (Int.castRingHom T) (μ.p i)

lemma poly_int : μ.poly ℤ = μ.p := by
  ext1 i
  simp [poly, MvPolynomial.map_id, show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim _ _]

lemma poly_map (f : R →+* S) (i) :
    MvPolynomial.map f (μ.poly R i) = μ.poly S i := by
  simp [poly, MvPolynomial.map_map, show f.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

lemma aeval_poly [Algebra R S] (g : GL n S) (i) :
    aeval (glEntries g) (μ.poly R i) = μ.value g i :=
  aeval_map_algebraMap R (glEntries g) (μ.p i)

/-- Scalar line. -/
def one : Moment n := ⟨.one, fun _ => 1⟩

lemma value_one_moment (g : GL n R) : one.value g = fun _ => 1 :=
  funext fun _ => _root_.map_one (aeval (glEntries g))

lemma works_one (g : GL n R) : one.Works g := by
  rw [Works, value_one_moment, value_one_moment]
  exact one_mulVec _

/-- Direct sum. -/
def plus : Moment n := ⟨μ.e.plus ν.e, Sum.elim μ.p ν.p⟩

lemma value_plus (g : GL n R) :
    (μ.plus ν).value g = Sum.elim (μ.value g) (ν.value g) :=
  funext fun i => by cases i <;> rfl

variable {μ ν} in
lemma Works.plus {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.plus ν).Works g := by
  rw [Works, value_plus, value_plus]
  exact (fromBlocks_mulVec_sumElim_diag ..).trans (congrArg₂ Sum.elim hμ hν)

/-- Tensor product. -/
def tens : Moment n := ⟨μ.e.tens ν.e, fun i => μ.p i.1 * ν.p i.2⟩

lemma value_tens (g : GL n R) :
    (μ.tens ν).value g = vecTensor (μ.value g) (ν.value g) :=
  funext fun _ => _root_.map_mul (aeval (glEntries g)) _ _

variable {μ ν} in
lemma Works.tens {g : GL n R} (hμ : μ.Works g) (hν : ν.Works g) : (μ.tens ν).Works g := by
  rw [Works, value_tens, value_tens]
  exact (kronecker_mulVec_vecTensor ..).trans
    (congrArg₂ (fun x y => vecTensor x y) hμ hν)

lemma poly_tens (i : μ.idx) (j : ν.idx) :
    (μ.tens ν).poly R (i,j) = μ.poly R i * ν.poly R j :=
  _root_.map_mul (MvPolynomial.map (Int.castRingHom R)) _ _

/-- Span as polynomials, not just functions on matrices. -/
def span (T : Type*) [CommRing T] : Submodule T (MvPolynomial (Bool × n × n) T) :=
  Submodule.span T (Set.range (μ.poly T))

open scoped Pointwise in
lemma span_tens :
    (μ.tens ν).span R = μ.span R * ν.span R := by
  unfold span
  rw [Submodule.span_mul_span]
  have h : Set.range ((μ.tens ν).poly R) =
      Set.range (μ.poly R) * Set.range (ν.poly R) := by
    ext x
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (poly_tens ..).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i,j), poly_tens ..⟩
  rw [h]

lemma range_one_poly :
    Set.range ((one (n := n)).poly R) = {1} := by
  change Set.range (fun _ : Unit => MvPolynomial.map _ 1) = _
  simp

lemma span_one : (one (n := n)).span R = 1 := by
  rw [span, range_one_poly]
  exact Submodule.one_eq_span.symm

/-- A column as a moment vector. -/
def col (j : n) : Moment n := ⟨.x, fun i => X (false,i,j)⟩

/-- A column of the contragredient. -/
def dualCol (j : n) : Moment n := ⟨.dual .x, fun i => X (true,j,i)⟩

lemma value_col (g : GL n R) (j : n) :
    (col j).value g = g.val.col j :=
  funext fun i => aeval_X (glEntries g) (false,i,j)

lemma value_dualCol (g : GL n R) (j : n) :
    (dualCol j).value g = (glDual g).val.col j :=
  funext fun i => aeval_X (glEntries g) (true,j,i)

lemma works_col (g : GL n R) (j : n) : (col j).Works g := by
  rw [Works, value_col, value_col, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one g.val)

lemma works_dualCol (g : GL n R) (j : n) : (dualCol j).Works g := by
  rw [Works, value_dualCol, value_dualCol, _root_.map_one, Units.val_one]
  exact congrArg (fun M : Matrix n n R => M.col j) (_root_.mul_one (glDual g).val)

/-- Coordinates, including constant 1. -/
def seed (l : List n) : Moment n :=
  l.foldr (fun j ν => ((col j).plus (dualCol j)).plus ν) one

lemma works_seed (g : GL n R) (l : List n) : (seed l).Works g := by
  induction l with
  | nil => exact works_one g
  | cons j l ih => exact ((works_col g j).plus (works_dualCol g j)).plus ih

open Set in
lemma range_seed_poly_aux (l : List n) :
    range ((seed l).poly R) =
      insert 1 (⋃ j ∈ l, range (fun i => X (false,i,j)) ∪ range (fun i => X (true,j,i))) := by
  induction l with
  | nil => simpa [seed] using (range_one_poly (n := n) (R := R))
  | cons j l ih =>
    have hadd (a b : Moment n) :
        range ((a.plus b).poly R) = range (a.poly R) ∪ range (b.poly R) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => by
        cases i with
        | inl i => exact .inl ⟨i, hi⟩
        | inr i => exact .inr ⟨i, hi⟩,
        fun h => by
          rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨.inl i, hi⟩
          · exact ⟨.inr i, hi⟩⟩
    change range ((((col j).plus (dualCol j)).plus (seed l)).poly R) = _
    rw [hadd, hadd, ih, union_insert]
    unfold poly
    simp [col, dualCol]

open Set in
lemma range_seed_poly {l : List n} (hl : ∀ i, i ∈ l) :
    range ((seed l).poly R) = insert 1 (range X) := by
  rw [range_seed_poly_aux]
  apply congrArg
  ext q
  simp only [mem_iUnion, mem_union, mem_range]
  constructor
  · rintro ⟨j, _, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨b, i, j⟩, rfl⟩
    cases b
    · exact ⟨j, hl _, .inl ⟨i, rfl⟩⟩
    · exact ⟨i, hl _, .inr ⟨j, rfl⟩⟩

/-- Moment vector realizing all monomials through degree d. -/
def full (l : List n) : ℕ → Moment n
  | 0 => one
  | d+1 => (full l d).tens (seed l)

theorem works_full (g : GL n R) (l : List n) (d : ℕ) :
    (full l d).Works g := by
  induction d with
  | zero => exact works_one _
  | succ d ih => exact ih.tens (works_seed ..)

theorem span_full {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ) :
    (full l d).span R = restrictTotalDegree (Bool × n × n) R d := by
  rw [restrictTotalDegree_eq_span_pow]
  induction d with
  | zero => rw [full, span_one, pow_zero]
  | succ d ih => rw [full, span_tens, ih, pow_succ, span, range_seed_poly hl]

/-- Expand a row into a polynomial. -/
def expand : (μ.idx → R) →ₗ[R] MvPolynomial (Bool × n × n) R :=
  Fintype.linearCombination R (μ.poly R)

theorem expand_apply (v : μ.idx → R) :
    μ.expand v = ∑ i, v i • μ.poly R i :=
  Fintype.linearCombination_apply ..

theorem range_expand :
    (μ.expand (R := R)).range = μ.span R :=
  Fintype.range_linearCombination ..

theorem map_expand (f : R →+* S) (v : μ.idx → R) :
    MvPolynomial.map f (μ.expand v) = μ.expand (f ∘ v) := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, map_C,
    Function.comp_apply, poly_map]

theorem aeval_expand [Algebra R S] (g : GL n S) (v : μ.idx → R) :
    aeval (glEntries g) (μ.expand v) = (algebraMap R S ∘ v) ⬝ᵥ μ.value g := by
  simp only [expand_apply, smul_eq_C_mul, _root_.map_sum, _root_.map_mul, aeval_C,
    aeval_poly, dotProduct, Function.comp_apply]

theorem exists_expand_full_iff {l : List n} (hl : ∀ i, i ∈ l) (d : ℕ)
    (p : MvPolynomial (Bool × n × n) R) :
    (∃ v, (full l d).expand v = p) ↔ p.totalDegree ≤ d := by
  rw [← LinearMap.mem_range, range_expand, span_full hl, mem_restrictTotalDegree]

end Moment

/-- Matrix coefficients for all polynomials of bounded degree. A single input
vector, and an output covector for each polynomial. Works over algebras.
-/
theorem exists_coeff_polys (n : Type) [DecidableEq n] [Fintype n] (d : ℕ) :
    ∃ (e : TensorExpr) (u : e.idx n → ℤ),
      ∀ (K : Type*) [CommRing K] (p : MvPolynomial (Bool × n × n) K),
        p.totalDegree ≤ d → ∃ v : e.idx n → K,
          ∀ (L : Type*) [CommRing L] [Algebra K L] (g : GL n L),
            aeval (glEntries g) p =
              (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (fun i => (u i : L))) := by
  let l : List n := Finset.univ.toList
  let μ := Moment.full l d
  refine ⟨μ.e, μ.input, ?_⟩
  intro K _ p hp
  have hl : ∀ i, i ∈ l := by simp [l]
  obtain ⟨v, rfl⟩ := (Moment.exists_expand_full_iff hl d p).mpr hp
  refine ⟨v, ?_⟩
  intro L _ _ g
  rw [Moment.aeval_expand, ← (Moment.works_full g l d).input_eq]

universe u v in
theorem exists_coeff_poly {K : Type u} [CommRing K] (p : MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u v : e.idx n → K),
      ∀ (L : Type v) [CommRing L] [Algebra K L] (g : GL n L),
        aeval (glEntries g) p =
          (algebraMap K L ∘ v) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K L ∘ u)) := by
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{u,v} n p.totalDegree
  obtain ⟨w, hw⟩ := h K p le_rfl
  refine ⟨e, fun i => (u i : K), w, ?_⟩
  intro L _ _ g
  rw [hw L g, show algebraMap K L ∘ (fun i => (u i : K)) = (fun i => (u i : L)) from
    funext fun _ => _root_.map_intCast _ _]

end OAI.NumberTheory.Transcendence.Groups
