module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coefficient extraction over a roots-of-unity grid

The exact sum formula and the bound: apply any linear functional to the coefficient
and to point values; the norm of the former cannot exceed all the latter norms.
Thus no loss in the degree or number of variables. Both results are stated for
univariate and multivariate polynomials over an arbitrary commutative `ℂ`-algebra.

This is the Fourier filter principle (compare e.g. `normalized_sum_zpow_primitive_root`
in `OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Separation/Fourier.lean`).
Here we use orthogonality of characters to treat the whole grid uniformly.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RootGrid

section Characters

variable {G : Type*} [Group G] [Fintype G]

lemma orthog {χ ψ : G →* ℂ} (hne : χ ≠ ψ) :
    ∑ g, (χ g)⁻¹ * ψ g = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, χ t ≠ ψ t := by
    by_contra! h
    exact hne (DFunLike.ext _ _ h)
  have hs : ((χ t)⁻¹ * ψ t) * (∑ g, (χ g)⁻¹ * ψ g) = ∑ g, (χ g)⁻¹ * ψ g := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv]
    exact mul_mul_mul_comm ..
  by_contra h
  have ht' := mul_right_cancel₀ h (hs.trans (one_mul _).symm)
  exact ht ((inv_mul_eq_one₀ ((Group.isUnit t).map χ).ne_zero).mp ht')

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

lemma sum_extract {ι : Type*} {s : Finset ι} {a : ι → A} {f : G → A}
    {χ : ι → G →* ℂ} {i : ι}
    (hf : ∀ g, f g = ∑ j ∈ s, χ j g • a j)
    (hsep : ∀ j ∈ s, χ i = χ j → i = j)
    (hs : i ∉ s → a i = 0) :
    ∑ g, (χ i g)⁻¹ • f g = (Fintype.card G : ℂ) • a i := by
  simp_rw [hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single i]
  · have hi (g : G) : (χ i g)⁻¹ * χ i g = 1 :=
      inv_mul_cancel₀ ((Group.isUnit g).map (χ i)).ne_zero
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · intro j hj hne
    rw [orthog (fun he => hne (hsep j hj he).symm), zero_smul]
  · intro hi
    rw [hs hi, smul_zero]

lemma exists_norm_eval {χ : G →* ℂ} {f : G → A} {a : A}
    (h : ∑ g, (χ g)⁻¹ • f g = (Fintype.card G : ℂ) • a)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (L : A →ₗ[ℂ] E) :
    ∃ g, ‖L a‖ ≤ ‖L (f g)‖ := by
  have hu (g : G) : ‖χ g‖ = 1 :=
    (χ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one
  obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image (fun g => ‖L (f g)‖) Finset.univ_nonempty
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨g, le_of_mul_le_mul_left ?_ hpos⟩
  calc
    _ = ‖L ((Fintype.card G : ℂ) • a)‖ := by simp only [map_smul, norm_smul, Complex.norm_natCast]
    _ ≤ ∑ _ : G, ‖L (f g)‖ := by
      rw [← h, map_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [map_smul, norm_smul, norm_inv, hu, inv_one, one_mul]
      exact hg t ht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Characters

section Roots

variable {n : ℕ} [NeZero n]

lemma of_fin_order (z : rootsOfUnity n ℂ) : IsOfFinOrder (z.val : ℂ) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, NeZero.pos n, by rw [← Units.val_pow_eq_pow_val, show z.val ^ n = 1 from z.property]; rfl⟩

lemma eq_of_pow_eq {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : ∀ z : rootsOfUnity n ℂ, (z.val : ℂ) ^ i = (z.val : ℂ) ^ j) :
    i = j := by
  let hp := Complex.isPrimitiveRoot_exp n NeZero.out
  exact hp.pow_inj hi hj (h hp.toRootsOfUnity)

end Roots

end OAI.NumberTheory.Transcendence.RootGrid

open OAI.NumberTheory.Transcendence.RootGrid

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

namespace Polynomial

private def rootChar (n i : ℕ) : rootsOfUnity n ℂ →* ℂ where
  toFun z := (z.val : ℂ) ^ i
  map_one' := by simp
  map_mul' := by intros; simp [mul_pow]

lemma sum_roots_extract {n : ℕ} [NeZero n] [Fintype (rootsOfUnity n ℂ)]
    {p : Polynomial A} (hp : p.natDegree < n) {i : ℕ} (hi : i < n) :
    ∑ z : rootsOfUnity n ℂ, ((z.val : ℂ) ^ i)⁻¹ • p.eval (algebraMap ℂ A z.val) =
      (Fintype.card (rootsOfUnity n ℂ) : ℂ) • p.coeff i := by
  refine sum_extract (a := p.coeff) (χ := rootChar n) (s := p.support) ?_ ?_ ?_
  · intro z
    rw [eval_eq_sum, sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm (p.coeff j), ← map_pow]
    rfl
  · intro j hj heq
    exact eq_of_pow_eq hi ((le_natDegree_of_mem_supp _ hj).trans_lt hp) (DFunLike.congr_fun heq)
  · simp

/-- A coefficient (also through any linear observation) is bounded by a value on
the circle; one may choose a root of unity. -/
lemma exists_root_norm_ge_coeff (p : Polynomial A) (i : ℕ) (L : A →ₗ[ℂ] E) :
    ∃ z : ℂ, IsOfFinOrder z ∧ ‖L (p.coeff i)‖ ≤ ‖L (p.eval (algebraMap ℂ A z))‖ := by
  let n := max p.natDegree i + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left ..)
  have hi : i < n := Nat.lt_succ_of_le (le_max_right ..)
  have : NeZero n := ⟨by omega⟩
  let := Fintype.ofFinite (rootsOfUnity n ℂ)
  obtain ⟨z, hz⟩ := exists_norm_eval (χ := rootChar n i) (sum_roots_extract hp hi) L
  exact ⟨_, of_fin_order z, hz⟩

end Polynomial

namespace MvPolynomial

variable {σ : Type*}

private def rootChar (n : ℕ) (d : σ →₀ ℕ) : (σ → rootsOfUnity n ℂ) →* ℂ where
  toFun z := d.prod fun i k => ((z i).val : ℂ) ^ k
  map_one' := by simp
  map_mul' := by intros; simp [mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

private lemma rootChar_single [Fintype σ] [DecidableEq σ] {n : ℕ} (d : σ →₀ ℕ)
    (i : σ) (z : rootsOfUnity n ℂ) :
    rootChar n d (fun j => if j = i then z else 1) = (z.val : ℂ) ^ d i := by
  change d.prod _ = _
  rw [Finsupp.prod_pow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

lemma sum_roots_extract [Finite σ] {n : ℕ} [NeZero n] [Fintype (σ → rootsOfUnity n ℂ)]
    {p : MvPolynomial σ A} (hp : ∀ i, p.degreeOf i < n) {d : σ →₀ ℕ} (hd : ∀ i, d i < n) :
    ∑ z : σ → rootsOfUnity n ℂ, (d.prod fun i k => ((z i).val : ℂ) ^ k)⁻¹ •
      eval (fun i => algebraMap ℂ A (z i).val) p =
    (Fintype.card (σ → rootsOfUnity n ℂ) : ℂ) • coeff d p := by
  classical
  refine sum_extract (a := fun e => coeff e p) (χ := rootChar n) (s := p.support) ?_ ?_ ?_
  · intro z
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_monomial, Algebra.smul_def, mul_comm (coeff e p)]
    simp [rootChar, Finsupp.prod]
  · intro e he heq
    let := Fintype.ofFinite σ
    ext i
    refine eq_of_pow_eq (hd i) ((le_degreeOf_of_mem_support i he).trans_lt (hp i)) ?_
    intro z
    rw [← rootChar_single, ← rootChar_single, heq]
  · exact notMem_support_iff.mp

lemma exists_root_norm_ge_coeff_of_degreeOf_lt [Finite σ] {n : ℕ} [NeZero n]
    {p : MvPolynomial σ A} (hp : ∀ i, p.degreeOf i < n) {d : σ →₀ ℕ} (hd : ∀ i, d i < n)
    (L : A →ₗ[ℂ] E) :
    ∃ z : σ → rootsOfUnity n ℂ, ‖L (coeff d p)‖ ≤
      ‖L (eval (fun i => algebraMap ℂ A (z i).val) p)‖ := by
  let := Fintype.ofFinite (σ → rootsOfUnity n ℂ)
  exact exists_norm_eval (χ := rootChar n d) (sum_roots_extract hp hd) L

/-- A coefficient (also through any linear observation) is bounded by a value at
a tuple of roots of unity. -/
lemma exists_root_norm_ge_coeff (p : MvPolynomial σ A) (d : σ →₀ ℕ) (L : A →ₗ[ℂ] E) :
    ∃ z : σ → ℂ, (∀ i, IsOfFinOrder (z i)) ∧
      ‖L (coeff d p)‖ ≤ ‖L (eval (fun i => algebraMap ℂ A (z i)) p)‖ := by
  classical
  by_cases hd : d ∈ p.support
  swap
  · refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    simp [notMem_support_iff.mp hd]
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  rw [support_rename_of_injective Subtype.val_injective] at hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  have hq : ∀ i, q.degreeOf i < q.totalDegree + 1 :=
    fun i => Nat.lt_succ_of_le (q.degreeOf_le_totalDegree i)
  obtain ⟨z, hz⟩ := exists_root_norm_ge_coeff_of_degreeOf_lt hq
    (fun i => (le_degreeOf_of_mem_support i he).trans_lt (hq i)) L
  let z' (i : σ) := if h : i ∈ s then z ⟨i, h⟩ else 1
  refine ⟨fun i => (z' i).val, fun _ => of_fin_order _, ?_⟩
  have heq : coeff (Finsupp.mapDomain Subtype.val e) (rename Subtype.val q) = coeff e q :=
    coeff_rename_mapDomain _ Subtype.val_injective q e
  rwa [eval_rename, heq,
    show (fun i => algebraMap ℂ A (z' i).val) ∘ (Subtype.val : s → σ) =
      (fun i => algebraMap ℂ A (z i).val) by funext i; simp [z']]

end MvPolynomial
