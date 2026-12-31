module

public import OAI.NumberTheory.Langlands.TeichmullerDigits

/-!
# Multiplication by Teichmüller elements scales each coordinate

We check the universal formula on ghost components for a ℚ-algebra,
then specialize, following the method of Mathlib's
`RingTheory.WittVector.Teichmuller`.
-/

namespace OAI.NumberTheory.Langlands.WittVector
open _root_.WittVector
open Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "W" => WittVector p

private lemma coeff_scale_rat {R : Type*} (a : MvPolynomial R ℚ)
    (x : W (MvPolynomial R ℚ)) (i : ℕ) :
    (teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  suffices h : teichmuller p a * x = mk p (fun j => a ^ p ^ j * x.coeff j) by rw [h]; rfl
  apply (ghostMap.bijective_of_invertible p _).1
  funext n
  rw [ghostMap_apply, ghostMap_apply, map_mul, ghostComponent_teichmuller,
    ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hjn, mul_left_comm]

private lemma coeff_scale_int {R : Type*} (a : MvPolynomial R ℤ)
    (x : W (MvPolynomial R ℤ)) (i : ℕ) :
    (teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  let f : MvPolynomial R ℤ →+* MvPolynomial R ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := MvPolynomial.map_injective _ Int.cast_injective
  apply hf
  rw [← map_coeff, map_mul, map_teichmuller, coeff_scale_rat, map_coeff, map_mul, map_pow]

variable {R : Type*} [CommRing R]

public lemma coeff_teichmuller_mul (a : R) (x : W R) (i : ℕ) :
    (teichmuller p a * x).coeff i = a ^ p ^ i * x.coeff i := by
  obtain ⟨a, rfl⟩ := MvPolynomial.counit_surjective R a
  obtain ⟨x, rfl⟩ := map_surjective _ (MvPolynomial.counit_surjective R) x
  rw [← map_teichmuller, ← map_mul, map_coeff, coeff_scale_int, map_mul, map_pow, map_coeff]

public lemma digit_teichmuller_mul [PerfectRing R p] (a : R) (x : W R) (i : ℕ) :
    (teichmuller p a * x).digit i = a * x.digit i := by
  apply (powMulEquiv R (p^i)).injective
  rw [powMulEquiv_apply, digit_pow, coeff_teichmuller_mul, powMulEquiv_apply,
    mul_pow, digit_pow]

end OAI.NumberTheory.Langlands.WittVector

namespace OAI.NumberTheory.Langlands.Witt.Laurent

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [PerfectRing R p] [AG.ZeroCast R p]

public lemma digit_teich_mul (a : R) (x : Laurent p R) (i : ℤ) :
    (teich p a * x).digit i = a * x.digit i := by
  obtain ⟨n,hn,y,hy⟩ := x.exists_clear (-i).toNat
  rw [digit_eq _ _ n (i+n).toNat (WittVector.teichmuller p a * y)
      (by rw [mul_assoc, hy, map_mul, teich_def]) (by omega),
    digit_eq _ _ n (i+n).toNat _ hy (by omega),
    WittVector.digit_teichmuller_mul]

end OAI.NumberTheory.Langlands.Witt.Laurent
