module

public import OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Degree
import OAI.NumberTheory.Vojta.Geometry.JetCounting.MonomialCosts

/-!
Comparing dimensions for coefficient spaces via multiplication tables.
This lets us restrict pilot coefficients to use *only* pilot coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open MvPolynomial Jacobian.Count Module

variable {I K R : Type}

section
variable [Finite I]

def frange (x : I → R) : Finset R := (Set.finite_range x).toFinset

lemma coe_frange (x : I → R) : (frange x : Set R) = Set.range x :=
  Set.Finite.coe_toFinset _

lemma mem_frange (x : I → R) (r) : r ∈ frange x ↔ ∃ i, x i = r :=
  Set.Finite.mem_toFinset _

end

lemma card_frange [Fintype I] (x : I → R) : (frange x).card ≤ Fintype.card I := by
  classical
  rw [show frange x = Finset.univ.image x from Finset.ext fun r => by simp [mem_frange]]
  exact Finset.card_image_le


variable [Field K] [CommRing R] [Algebra K R]

open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner in
lemma cost_frange [Finite I] (x : I → R) {b : ℝ} (hb : 0 ≤ b) (r) :
    r ∈ cost K (frange x) b ↔
      ∃ P : MvPolynomial I K, P.totalDegree ≤ ⌊b⌋₊ ∧ aeval x P = r := by
  rw [cost_eq_pow hb, coe_frange]
  change r ∈ productsLe K x _ ↔ _
  rw [← map_restrict, Submodule.mem_map]
  simp only [mem_restrictTotalDegree]
  rfl

variable {Λ T : Type} [CommRing Λ] [CommRing T]

/-- After allowing a common denominator, multiplying by any generator
has a matrix over pilot coordinates, of degree at most C. -/
structure Table (c : Λ →+* T) (s : Set T) (t : I → T) where
  J : Type
  [fin : Fintype J]
  v : J → T
  one : ∃ i, v i = 1
  z : T
  C : ℕ
  step : ∀ x ∈ insert 1 s, ∀ i, ∃ P : J → MvPolynomial I Λ,
    (∀ j, (P j).totalDegree ≤ C) ∧
    x * v i = z * ∑ j, eval₂Hom c t (P j) * v j

attribute [instance] Table.fin

namespace Table
variable {c : Λ →+* T} {s : Set T} {t : I → T}
variable (w : Table c s t) [Fintype I]

private def combine (V : Submodule K R) (φ : T →+* R) (n : ℕ) :
    (w.J → V) →ₗ[K] R where
  toFun x := φ w.z ^ n * ∑ j, (x j : R) * φ (w.v j)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a x := by simp [← Finset.smul_sum]


variable (φ : T →+* R) (k : Λ →+* K) (hk : φ.comp c = (algebraMap K R).comp k)

private def space (n : ℕ) : Submodule K R :=
  (w.combine (cost K (frange (φ ∘ t)) (w.C * (n : ℝ))) φ n).range

include k hk in
private lemma space_mul {x} (hx : x ∈ insert 1 s)
    {n : ℕ} {y} (hy : y ∈ w.space (K := K) φ n) :
    φ x * y ∈ w.space (K := K) φ (n+1) := by
  obtain ⟨a, rfl⟩ := hy
  change φ x * (_ * ∑ j, _ * _) ∈ _
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  obtain ⟨P, hP, he⟩ := w.step x hx i
  let b j := eval₂Hom (φ.comp c) (φ ∘ t) (P j)
  have hb (j) : b j ∈ cost K (frange (φ ∘ t)) w.C := by
    rw [cost_frange _ (Nat.cast_nonneg _), Nat.floor_natCast]
    refine ⟨map k (P j), le_trans ?_ (hP j), ?_⟩
    · exact Finset.sup_mono (support_map_subset k (P j))
    · rw [aeval_def, eval₂_map, ← hk]
      rfl
  refine ⟨fun j => ⟨(a i : R) * b j, ?_⟩, ?_⟩

  · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact mul_mem_cost (a i).2 (hb j)
  · change _ * ∑ j, ((a i : R) * b j) * _ = _
    simp only [mul_assoc, ← Finset.mul_sum, pow_succ]
    have hh : φ x * φ (w.v i) = φ w.z * ∑ j, b j * φ (w.v j) := by
      rw [← map_mul, he]
      simp only [map_mul, map_sum, map_eval₂Hom]
      rfl
    rw [mul_left_comm (φ x), mul_left_comm (φ x), hh, mul_left_comm (φ w.z)]

include k hk in
lemma ratio (s' : Finset R) (h : ↑s' ⊆ φ '' s) (n : ℕ) :
    finrank K (cost K s' n) ≤
      Fintype.card w.J * finrank K (cost K (frange (φ ∘ t)) (w.C*n : ℕ)) := by
  have incl : cost K s' n ≤ w.space φ n := by
    rw [cost_eq_pow (Nat.cast_nonneg _), Nat.floor_natCast]
    induction n with
    | zero =>
      classical
      rw [pow_zero, Submodule.one_le]
      obtain ⟨i, hi⟩ := w.one
      refine ⟨fun j => ⟨if j = i then 1 else 0, ?_⟩, ?_⟩
      · split
        · exact one_mem_cost (by positivity)
        · exact Submodule.zero_mem _
      · simp [combine, ite_mul, hi]
    | succ n ih =>
      rw [pow_succ', Submodule.mul_le]
      intro x hx y hy
      suffices Submodule.span K (insert 1 (s' : Set R)) ≤
          (w.space φ (n+1)).comap (LinearMap.mulRight K y) from this hx
      rw [Submodule.span_le]
      intro z hz

      have h' : insert 1 (s' : Set R) ⊆ φ '' insert 1 s := by
        rw [Set.image_insert_eq, map_one]
        exact Set.insert_subset_insert h
      obtain ⟨x, hx, rfl⟩ := h' hz
      exact w.space_mul φ k hk hx (ih hy)
  unfold space at incl
  refine (Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le _ |>.trans ?_)
  rw [finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.cast_mul]

end Table
end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
