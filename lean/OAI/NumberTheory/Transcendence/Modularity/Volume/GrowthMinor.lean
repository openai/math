module

public import OAI.NumberTheory.Transcendence.Shared.Compound
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-! # Large minor via Jacobi and Cauchy–Binet

Use compounds (`OAI.NumberTheory.Transcendence.Shared.Compound`, incorporating the
Cauchy–Binet step from the OpenAI release) to extract a well-conditioned
minor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A compound of a nonsingular matrix has cokernel killed by
the original determinant (not its power). -/
theorem compound_inverse {R : Type*} [CommRing R] [IsDomain R]
    (E : Matrix I I R) (he : E.det ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card I) :
    ∃ B, E.compound r * B = E.det • 1 := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have eq : f E.det = (E.map f).det := f.map_det E
  have hu : IsUnit (E.map f).det := by
    rw [← eq, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff f hf).mpr he
  let C := ((E.map f)⁻¹).compound r
  have ex (i j) : ∃ x, f x = (E.map f).det * C i j := by
    have h := compound_inv_apply (Nat.sub_add_cancel hr) hu i j
    rw [compound_map, map_apply, mul_assoc] at h
    generalize Equiv.Perm.sign (_ : Equiv.Perm I) = u at h
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [Units.val_one, Int.cast_one, one_mul] at h
      exact ⟨_, h.symm⟩
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_eq_iff_eq_neg, ← map_neg] at h
      exact ⟨_, h.symm⟩
  choose b hb using ex
  have hb' : (Matrix.of b).map f = (E.map f).det • C :=
    Matrix.ext fun _ _ => hb _ _
  refine ⟨Matrix.of b, ?_⟩
  apply Matrix.map_injective hf
  dsimp only
  unfold C at hb'
  rw [Matrix.map_mul, ← compound_map, hb', Matrix.mul_smul, ← compound_mul,
    mul_nonsing_inv _ hu, compound_one, ← eq]
  ext i j; by_cases h : i = j <;> simp [h]


open Arith.Local

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- If `M = Eᵀ diag(w) E`, some `r`-minor divides
`det(E)^2` times any `r`-fold product of distinct-index weights. -/
theorem minor_dvd (M E : Matrix I I (integers L)) (w : I → integers L)
    (hm : M = Eᵀ * diagonal w * E) (S : Finset I) :
    ∃ a b : Fin S.card → I, (M.submatrix a b).det ∣ E.det^2 * ∏ i ∈ S, w i := by
  let s : Set.powersetCard I S.card := ⟨S,rfl⟩
  have : Nonempty (Set.powersetCard I S.card) := ⟨s⟩
  obtain ⟨⟨i,j⟩, h⟩ := Finite.exists_max fun ij : Set.powersetCard I S.card × _ =>
    ‖M.compound S.card ij.1 ij.2‖
  refine ⟨enumSub i, enumSub j, ?_⟩
  by_cases he : E.det = 0
  · simp [he]
  obtain ⟨B,hB⟩ := compound_inverse E he (Finset.card_le_univ S)
  have e : Bᵀ * M.compound S.card * B =
      E.det^2 • (diagonal w).compound S.card := by
    rw [hm, compound_mul, compound_mul, compound_transpose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, hB, transpose_smul, transpose_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  replace e := congrArg (· s s) e
  rw [Matrix.smul_apply, smul_eq_mul, compound_diagonal, diagonal_apply_eq] at e
  change _ ∣ _ * (∏ k ∈ s.val, w k)
  rw [← e, Matrix.mul_apply]
  refine Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left ?_ _
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (dvd_iff_norm_le.mpr (h (a,b))) _

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra K L]

theorem minor_dvd_of_map (M : Matrix I I (integers K))
    (E : Matrix I I (integers L)) (w : I → integers L)
    (hm : ∀ i j, algebraMap (integers K) (integers L) (M i j)
      = ∑ k, w k * (E k i * E k j))
    (S : Finset I) (p d c : ℕ)
    (he : E.det ∣ (p : integers L)^d)
    (hw : ∀ i ∈ S, w i ∣ (p : integers L)^c) :
    ∃ a b : Fin S.card → I, (M.submatrix a b).det ∣ (p : integers K) ^ (d*2+c*S.card) := by
  let f := algebraMap (integers K) (integers L)
  have h : M.map f = Eᵀ * diagonal w * E := by
    ext i j : 1
    rw [Matrix.map_apply, hm, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_diagonal, transpose_apply, ← mul_assoc, mul_comm (w k)]
  obtain ⟨a,b,hab⟩ := minor_dvd _ E w h S
  refine ⟨a,b,?_⟩
  suffices f (M.submatrix a b).det ∣ f ((p : integers K) ^ (d*2+c*S.card)) by
    simpa only [f, dvd_iff_norm_le, norm_algebraMap_integers] using this
  rw [f.map_det, map_pow, map_natCast, pow_add, pow_mul, pow_mul]
  refine dvd_trans hab (mul_dvd_mul (pow_dvd_pow_of_dvd he _) ?_)
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ hw

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
