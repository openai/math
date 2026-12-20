module

public import Mathlib.Data.Finite.Sigma
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Finite coefficient boxes

Each nonzero polynomial vector admits a primitive representative of its line.
Using only the monomials in that representative as our box of coefficients,
the line condition forces uniqueness up to scalar (in the base field).
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize

open MvPolynomial

variable {J σ R K : Type*} [CommRing R] [Field K]

/-- Cross multiplication. -/
def Cross (u v : J → R) : Prop := ∀ i j, u i * v j = u j * v i

namespace Cross

variable {u v w : J → R}

lemma symm (h : Cross u v) : Cross v u :=
  fun i j => by rw [mul_comm, h j i, mul_comm]

lemma of_mul (r : R) (e : ∀ i, v i = u i * r) : Cross u v :=
  fun i j => by rw [e i, e j, mul_left_comm]

lemma trans [IsDomain R] (h : Cross u v) (g : Cross v w) (hv : v ≠ 0) : Cross u w := by
  obtain ⟨k, hk : v _ ≠ 0⟩ := Function.ne_iff.mp hv
  intro i j
  apply mul_left_cancel₀ hk
  calc
    v k * (u i * w j)
        = u i * (v j * w k) := by rw [mul_left_comm, g]
    _ = u j * (v i * w k) := by rw [← mul_assoc, h, mul_assoc]
    _ = v k * (u j * w i) := by rw [g, mul_left_comm]

lemma scale {u v : J → K} (h : Cross u v) (hu : u ≠ 0) :
    ∃ r, ∀ i, v i = u i * r := by
  obtain ⟨k, hk : u _ ≠ 0⟩ := Function.ne_iff.mp hu
  refine ⟨v k / u k, fun i => ?_⟩
  rw [← mul_div_assoc, eq_div_iff hk, mul_comm, h]

end Cross

/-- A primitive vector on a line. -/
structure Primitive (p : J → R) : Prop where
  ne : p ≠ 0
  factor (q : J → R) : Cross p q → ∃ h : R, ∀ j, q j = p j * h

private lemma primitive_gcd [Fintype J] [IsDomain R] [UniqueFactorizationMonoid R]
    (r : J → R) (hr : r ≠ 0) : ∃ p, Cross p r ∧ Primitive p := by
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨j, hj : r _ ≠ 0⟩ := Function.ne_iff.mp hr
  obtain ⟨p, he, hp⟩ := Finset.extract_gcd r ⟨j, Finset.mem_univ j⟩
  simp only [Finset.mem_univ, forall_true_left] at he
  rw [he] at hj
  have hpj := right_ne_zero_of_mul hj
  refine ⟨p, .of_mul _ (fun i => (he i).trans (mul_comm ..)),
    Function.ne_iff.mpr ⟨j, hpj⟩, fun q h => ?_⟩
  have hd : p j ∣ Finset.univ.gcd fun i => p i * q j :=
    Finset.dvd_gcd fun i _ => by rw [h]; exact dvd_mul_right ..
  replace hd := hd.trans (Finset.univ.gcd_mul_right' p (q j)).dvd
  rw [hp, one_mul] at hd
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, fun i => mul_left_cancel₀ hpj ?_⟩
  rw [h, ha, mul_left_comm]

lemma exists_poly_primitive [Finite J] (r : J → MvPolynomial σ K) (hr : r ≠ 0) :
    ∃ p, Cross p r ∧ Primitive p := by
  cases nonempty_fintype J
  exact primitive_gcd r hr

lemma Primitive.unique_up_to_const {p q : J → MvPolynomial σ K}
    (hp : Primitive p) (h : Cross p q)
    (hs : ∀ j, (q j).support ⊆ (p j).support) :
    ∃ a, ∀ j, q j = C a * p j := by
  obtain ⟨f, e⟩ := hp.factor q h
  have hdeg : f.totalDegree = 0 := by
    rcases eq_or_ne f 0 with rfl | hn
    · simp
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp.ne
    have hle := totalDegree_le_of_support_subset (hs j)
    rw [e, totalDegree_mul_of_isDomain hj hn] at hle
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hdeg] at e
  exact ⟨_, fun j => (e j).trans (mul_comm ..)⟩

/-- A finite box of coefficients (when J is finite). -/
structure Box (J σ : Type*) where
  terms : J → Finset (σ →₀ ℕ)

namespace Box

variable (t : Box J σ)

abbrev Index := (j : J) × ↥(t.terms j)

/-- Assemble a polynomial tuple from coefficients. -/
def form (v : t.Index → R) (j : J) : MvPolynomial σ R :=
  ∑ n ∈ (t.terms j).attach, monomial n.val (v ⟨j, n⟩)

lemma coeff_form_mem (v : t.Index → R) {j n} (hn : n ∈ t.terms j) :
    (t.form v j).coeff n = v ⟨j, n, hn⟩ := by
  classical
  rw [form, coeff_sum, Finset.sum_eq_single_of_mem ⟨n, hn⟩ (Finset.mem_attach ..)]
  · rw [coeff_monomial, if_pos rfl]
  · intro m _ hm
    rw [coeff_monomial, if_neg (fun e => hm (Subtype.ext e))]

lemma coeff_form_notMem (v : t.Index → R) {j n} (hn : n ∉ t.terms j) :
    (t.form v j).coeff n = 0 := by
  classical
  rw [form, coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_monomial, if_neg (fun (e : m.val = n) => hn (e ▸ m.2))]

lemma support_form (v : t.Index → R) (j) : (t.form v j).support ⊆ t.terms j :=
  fun _ hn => by_contra fun h => mem_support_iff.mp hn (t.coeff_form_notMem v h)

lemma form_map {S : Type*} [CommRing S] (f : R →+* S) (v : t.Index → R) (j) :
    t.form (f ∘ v) j = map f (t.form v j) := by
  simp only [form, map_sum, map_monomial, Function.comp_apply]

lemma form_smul (a : R) (v : t.Index → R) (j) :
    t.form (a • v) j = C a * t.form v j := by
  ext n
  rw [coeff_C_mul]
  by_cases hn : n ∈ t.terms j
  · rw [coeff_form_mem _ _ hn, coeff_form_mem _ _ hn]
    rfl
  · rw [coeff_form_notMem _ _ hn, coeff_form_notMem _ _ hn, mul_zero]

lemma form_ne {v : t.Index → R} (hv : v ≠ 0) : t.form v ≠ 0 := by
  obtain ⟨⟨j, n, hn⟩, hv⟩ := Function.ne_iff.mp hv
  intro h
  exact hv (by rw [← coeff_form_mem t v hn, h, Pi.zero_apply]; rfl)

/-- Use exactly the monomials of a given tuple. -/
def ofTuple (p : J → MvPolynomial σ R) : Box J σ := ⟨fun j => (p j).support⟩

def vec (p : J → MvPolynomial σ R) (i : (ofTuple p).Index) : R :=
  (p i.1).coeff i.2.val

lemma form_vec (p : J → MvPolynomial σ R) (j) :
    (ofTuple p).form (vec p) j = p j := by
  ext n
  by_cases h : n ∈ (ofTuple p).terms j
  · rw [coeff_form_mem _ _ h]; rfl
  · rw [coeff_form_notMem _ _ h]
    exact (notMem_support_iff.mp h).symm

lemma vec_of_cross {p : J → MvPolynomial σ K} (hp : Primitive p)
    {v : (ofTuple p).Index → K} (h : Cross p ((ofTuple p).form v)) :
    ∃ a : K, v = a • vec p := by
  obtain ⟨a, e⟩ := hp.unique_up_to_const h (support_form (ofTuple p) v)
  refine ⟨a, funext ?_⟩
  rintro ⟨j, n, hn⟩
  rw [← coeff_form_mem _ v hn, e, coeff_C_mul]
  rfl

end Box

end SAV.Projectivize
