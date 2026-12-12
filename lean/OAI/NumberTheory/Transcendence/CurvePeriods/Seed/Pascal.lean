module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# One clock

Basic calculations for the single-variable translation and differential
operators used at B. No truncation ambiguity: operators on polynomials,
read out in a finite range of coefficients.

A key calculation (`packet`) is a communication trick. To recover an
output jet at a center, it suffices to apply the *same* operator on a
shorter input polynomial determined locally at another center.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Polynomial

variable {R : Type}

section
variable [CommSemiring R] {n : ℕ}

theorem map_pascal {S : Type} [CommSemiring S] (f : R →+* S)
    (x : R) (k i : ℕ) : f (pascal x k i) = pascal (f x) k i := by
  simp [pascal]

theorem pascal_high (x : R) {k i : ℕ} (h : i < k) :
    pascal x k i = 0 := by
  simp [pascal, Nat.choose_eq_zero_of_lt h]

theorem translateMat_eq_pascal (x : R) {m n : ℕ} (k : Fin m) (i : Fin n) :
    translateMat m n x k i = pascal x k.val i.val :=
  translateMat_apply ..

theorem coeff_taylor_pow (x : R) (k i : ℕ) :
    (taylor x (X ^ i)).coeff k = pascal x k i :=
  translateMat_eq_pascal x (Fin.last k) (Fin.last i)

theorem pascal_zero (k i : ℕ) :
    pascal (0 : R) k i = if k = i then 1 else 0 := by
  rw [← coeff_taylor_pow, taylor_zero, coeff_X_pow]

theorem pascal_apply (x : R) (k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (taylor x f).coeff k =
      ∑ i : Fin n, pascal x k i.val * f.coeff i.val := by
  simpa only [translateMat_eq_pascal, Fin.val_last] using
    coeff_taylor_eq_sum_translateMat (k+1) n x f hf (Fin.last k)

theorem pascal_add (x y : R) (k : ℕ) (i : Fin n) :
    pascal (x+y) k i.val = ∑ j : Fin n, pascal x k j.val * pascal y j.val i.val := by
  have h := congrArg (fun A : Matrix (Fin (k+1)) (Fin n) R => A (Fin.last k) i)
    (translateMat_mul le_rfl x y)
  simp only [Matrix.mul_apply, translateMat_eq_pascal] at h
  exact h.symm

theorem pascal_scale (c x : R) (k i : ℕ) :
    pascal x k i * c ^ i = c ^ k * pascal (c*x) k i := by
  rcases lt_or_ge i k with h | h
  · simp [pascal_high _ h]
  have hc : c ^ i = c ^ k * c ^ (i-k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  simp only [pascal, mul_pow, hc]
  ring

theorem taylor_hasse (x : R) (a : ℕ) (f : R[X]) :
    taylor x (hasseDeriv a f) = hasseDeriv a (taylor x f) := by
  ext k
  rw [taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    hasseDeriv_coeff, taylor_coeff]
  rw [Nat.choose_symm_add]
  simp [nsmul_eq_mul]

def applyOp (x : R) (a b : ℕ) : R[X] →ₗ[R] R[X] where
  toFun f := X^b * hasseDeriv a (taylor x f)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

theorem applyOp_eq (x : R) (a b : ℕ) (f : R[X]) :
    applyOp x a b f = X^b * hasseDeriv a (taylor x f) :=
  rfl

theorem coeff_applyOp_pow (x : R) (a b k i : ℕ) :
    (applyOp x a b (X^i)).coeff k = op x a b k i := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, coeff_taylor_pow]
  rfl

theorem op_high (x : R) {a b k i : ℕ} (h : i + b < k + a) :
    op x a b k i = 0 := by
  rw [op]; split
  · rw [pascal_high _ (by omega), mul_zero]
  · rfl

theorem op_zero (a b k i : ℕ) :
    op (0 : R) a b k i = if i+b = k+a then (i.choose a : R) else 0 := by
  rw [op, pascal_zero]
  by_cases h : b ≤ k
  · rw [ite_eq_left h]
    by_cases e : k - b + a = i
    · rw [ite_eq_left e, ite_eq_left (by omega), mul_one, e]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right h]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl

theorem coeff_applyOp (x : R) (a b k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (applyOp x a b f).coeff k =
      ∑ i : Fin n, op x a b k i.val * f.coeff i.val := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, pascal_apply x _ f hf]
  by_cases h : b ≤ k
  · simp [op, h, Finset.mul_sum, mul_assoc]
  · simp [op, h]

theorem natDegree_applyOp (x : R) {a b extra : ℕ}
    (hb : b ≤ a + extra) (f : R[X]) :
    (applyOp x a b f).natDegree ≤ f.natDegree + extra := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_applyOp _ _ _ _ _ (Nat.lt_succ_self _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [op_high _ (by omega), zero_mul]

/-- The constant-coefficient differential operator preceding the multiplication
by `X^b` is determined by its projection to output constant term. -/
theorem op_flat (x : R) (a b k i : ℕ) :
    op x a b k i =
      (if b ≤ k then (i.choose (k-b) : R) else 0) * pascal x a (i-(k-b)) := by
  rw [op]
  split
  · let d := k-b
    change ((d+a).choose a : R) * pascal x (d+a) i =
      (i.choose d : R) * pascal x a (i-d)
    rw [pascal, pascal, Nat.sub_sub, ← mul_assoc, ← mul_assoc,
      mul_comm ((d+a).choose a : R), ← Nat.cast_mul, ← Nat.cast_mul]
    rw [← Nat.choose_symm_add, Nat.choose_mul (Nat.le_add_right d a), Nat.add_sub_cancel_left]
  · rw [zero_mul]

theorem pascal_add_high (x y : R) (a i : ℕ) (hi : i < n) :
    pascal (x+y) a i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * pascal x (a+e) i := by
  let g j := pascal y a j * pascal x j i
  calc
    pascal (x+y) a i = ∑ j ∈ Finset.range (a+n), g j := by
      rw [add_comm x y, ← Fin.sum_univ_eq_sum_range]
      exact pascal_add _ _ _ ⟨i, by omega⟩
    _ = ∑ e ∈ Finset.range n, g (a+e) := by
      have h : ∑ j ∈ Finset.range a, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        dsimp [g]
        rw [pascal_high _ (Finset.mem_range.mp hj), zero_mul]
      rw [Finset.sum_range_add, h, zero_add]
    _ = _ := by simp [g, pascal]

theorem op_add (x y : R) (a b k i : ℕ) (hi : i < n) :
    op (x+y) a b k i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * op x (a+e) b k i := by
  rw [op_flat, pascal_add_high _ _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) hi),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [op_flat, mul_left_comm]

def polyOfCoeffs (f : Fin n → R) : R[X] :=
  (degreeLTEquiv R n).symm f

theorem polyOfCoeffs_degree (f : Fin n → R) : (polyOfCoeffs f).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv R n).symm f).property

theorem polyOfCoeffs_coeff (f : Fin n → R) (i : Fin n) :
    (polyOfCoeffs f).coeff i = f i :=
  congrFun ((degreeLTEquiv R n).apply_symm_apply f) i

theorem polyOfCoeffs_natDegree (f : Fin n → R) (hn : 0 < n) :
    (polyOfCoeffs f).natDegree < n := by
  by_cases h : polyOfCoeffs f = 0
  · rwa [h, natDegree_zero]
  · exact (natDegree_lt_iff_degree_lt h).mpr (polyOfCoeffs_degree f)

end

/-! ## Short packets -/

section

variable [CommRing R]

/-- Encoding of a monomial into a polynomial of length K with the
same Taylor coefficients at w through order K−1. -/
def shorten (K : ℕ) (w : R) (i : ℕ) : R[X] :=
  taylor (-w) (polyOfCoeffs (fun j : Fin K => pascal w j.val i))

variable {K : ℕ}

theorem natDegree_shorten (hK : 0 < K) (w : R) (i : ℕ) :
    (shorten K w i).natDegree < K := by
  rw [shorten, natDegree_taylor]
  exact polyOfCoeffs_natDegree _ hK

theorem taylor_shorten (w : R) (i : ℕ) {k : ℕ} (hk : k < K) :
    (taylor w (X^i)).coeff k = (taylor w (shorten K w i)).coeff k := by
  rw [coeff_taylor_pow, shorten, taylor_taylor, add_neg_cancel, taylor_zero]
  exact (polyOfCoeffs_coeff (fun j => pascal w j.val i) ⟨k, hk⟩).symm

theorem output_shorten (v y : R) {a j : ℕ} (b i : ℕ) (hj : j + a < K) :
    (taylor v (applyOp y a b (X^i))).coeff j =
    (taylor v (applyOp y a b (shorten K (v+y) i))).coeff j := by
  simp only [applyOp_eq, taylor_mul, taylor_hasse, taylor_taylor, coeff_mul,
    hasseDeriv_coeff]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [taylor_shorten (v+y) i (K := K)]
  have := Finset.mem_antidiagonal.mp hd
  omega

def packetCode (K : ℕ) (w : R) (i : ℕ) (u : ℕ) : R :=
  (shorten K w i).coeff u

/-- Read jet of output computed on a long input, by shortening the input
at v+y, applying the same operator on short registers (without needing v
for this middle step), and reading at v. D/K are input lengths; output
may grow by extra. -/
theorem packet (v y : R) {D extra a b j : ℕ} (hb : b ≤ a + extra)
    (hj : j+a < K) (i : Fin D) :
    ∑ k : Fin (D+extra), pascal v j k.val * op y a b k.val i.val =
      ∑ k : Fin (K+extra), pascal v j k.val *
        ∑ u : Fin K, op y a b k.val u.val * packetCode K (v+y) i.val u.val := by
  have hs := natDegree_shorten (K := K) (by omega) (v+y) i.val
  have long : (applyOp y a b (X^i.val)).natDegree < D+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _)
      (Nat.add_lt_add_right ((natDegree_X_pow_le _).trans_lt i.isLt) _)
  have short : (applyOp y a b (shorten K (v+y) i.val)).natDegree < K+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _) (Nat.add_lt_add_right hs _)
  simp_rw [packetCode, ← coeff_applyOp _ _ _ _ _ hs, ← coeff_applyOp_pow]
  rw [← pascal_apply _ _ _ long, ← pascal_apply _ _ _ short]
  exact output_shorten v y b _ hj

end

/-! ## Rectangular jets -/

abbrev Monos {I : Type} (D : I → ℕ) :=
  ∀ i, Fin (D i)

def inds {I : Type} {D : I → ℕ} (b : Monos D) (i : I) : ℕ :=
  (b i).val

section
variable {I : Type} [Fintype I] {D : I → ℕ} [CommSemiring R]

def jetRow (x : I → R) (j : I → ℕ) (b : Monos D) : R :=
  ∏ i, pascal (x i) (j i) (b i).val

theorem map_jetRow {S : Type} [CommSemiring S] (f : R →+* S)
    (x : I → R) (j : I → ℕ) (b : Monos D) :
    f (jetRow x j b) = jetRow (f ∘ x) j b := by
  simp [jetRow, map_pascal]

theorem jetRow_zero (a b : Monos D) :
    jetRow (R := R) 0 (inds a) b = if a = b then 1 else 0 := by
  simp [jetRow, inds, pascal_zero, Finset.prod_ite_zero, Fin.ext_iff, funext_iff]

variable [DecidableEq I]

theorem jetRow_add (x y : I → R) (j : I → ℕ) (b : Monos D) :
    jetRow (x+y) j b = ∑ a : Monos D, jetRow x j a * jetRow y (inds a) b := by
  simp only [jetRow, Pi.add_apply, pascal_add, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum ..

def boxJet (x : I → R) (j : I → ℕ) (f : Monos D → R) : R :=
  ∑ b, jetRow x j b * f b

theorem boxJet_zero (a : Monos D) (f : Monos D → R) : boxJet 0 (inds a) f = f a := by
  simp [boxJet, jetRow_zero]

theorem boxJet_add (x y : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet (x+y) j f = boxJet x j (fun a : Monos D => boxJet y (inds a) f) := by
  simp only [boxJet, jetRow_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem boxJet_scale (c : R) (x : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet x j (fun b => c ^ (∑ i, inds b i) * f b) =
      c ^ (∑ i, j i) * boxJet (fun i => c * x i) j f := by
  rw [boxJet, boxJet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  simp only [jetRow, inds, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, pascal_scale]

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
