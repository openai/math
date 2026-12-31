module
public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.Satake.Sum
public import OAI.NumberTheory.Langlands.MGL.Cat
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Borel modulus identities

For a minuscule step, the Borel half-modulus compensates exactly
for the number of echelon cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Satake

open MGL Finset

variable {n a b : ℕ}

/-- Diagonal of a minuscule step. -/
abbrev stepDiag (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (J : Finset (Fin n)) (i : Fin n) :=
  if i ∈ J then uniformizer K else 1

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma cat_prod (h : a+b=n) {M : Type*} [CommMonoid M] (f : Fin n → M) :
    ∏ i, f i = (∏ i, f (catL h i)) * ∏ j, f (catR h j) := by
  rw [← Equiv.prod_comp (catIdx h), Fintype.prod_sum_type]
  rfl

lemma borelDelta_cat (h : a+b=n) (x : Fin a → Kˣ) (y : Fin b → Kˣ) :
    borelDelta (cat h x y) =
      borelDelta x * ((∏ i, uvol (x i)) ^ b / (∏ j, uvol (y j)) ^ a) * borelDelta y := by
  have ll (i j) : catL h i < catL h j ↔ i < j := Iff.rfl
  have rr (i j) : catR h i < catR h j ↔ i < j := Nat.add_lt_add_iff_left
  have lr (i j) : catL h i < catR h j := Nat.lt_add_right _ i.isLt

  simp only [borelDelta_apply, prod_filter, cat_prod h]
  simp [ll,rr,lr,fun i j => (lr i j).not_gt, prod_mul_distrib,prod_div_distrib,prod_pow]

variable [IsUltrametricDist K]

private lemma pairPower (J : Finset (Fin n)) (q : ℝ) :
    q ^ (pairs J).card = ∏ i, ∏ j, if i ∈ J ∧ j ∉ J ∧ i < j then q else 1 := by
  rw [← Fintype.prod_prod_type']
  simp [pairs,← prod_filter]

private lemma totalPower (J : Finset (Fin n)) (q : ℝ) :
    (∏ i, ∏ j, if i ∈ J ∧ j ∉ J then q else 1) = q ^ (J.card * (n - J.card)) := by
  rw [← Fintype.prod_prod_type', ← prod_filter,
    show univ.filter (fun p : Fin n × Fin n => p.1 ∈ J ∧ p.2 ∉ J) = J ×ˢ Jᶜ by ext; simp]
  simp [card_compl]


lemma sqrt_borelDelta_step (J : Finset (Fin n)) :
    (resCard K : ℝ) ^ (pairs J).card * √(borelDelta (stepDiag K J)) =
      √(resCard K) ^ (J.card * (n-J.card)) := by
  let q := (resCard K : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr ((one_lt_resCard K).trans' zero_lt_one)
  have hu : uvol (uniformizer K) = q⁻¹ := coe_modulus_uniformizer K
  have hstep : q ^ (pairs J).card * borelDelta (stepDiag K J) =
      ∏ i, ∏ j, if j ∈ J ∧ i ∉ J ∧ i < j then q else 1 := by
    simp only [pairPower,borelDelta_apply,prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases h : i < j
    · by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
        simp [h,hi,hj,stepDiag,hu,hq.ne']
    · simp [h]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (borelDelta_pos _).le, sq, mul_assoc, hstep, prod_comm,
    pairPower, pow_right_comm, Real.sq_sqrt (by positivity), ← totalPower]
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.not_gt]
  · simp
  · simp [h,h.not_gt,q]

omit [LocalFld K] in
lemma echU_mem_unip {r : ℕ} (p : Ech n K r) : echU p ∈ unip n K := by
  refine mem_unip.mpr fun i j h => ?_
  simp [echU, val_fromIntegers_apply, shearInt, shear_apply,
    h.not_gt, Matrix.one_apply]
  split <;> rfl

end OAI.NumberTheory.Langlands.Satake
