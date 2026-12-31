module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Sheet

/-!
# Clearing denominators on a sheet

Scaled section lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Matrix

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ι : Type*}

local notation "O" => integers K
local notation "p" => (resChar K : ℕ)

lemma exists_scale [Finite ι] (x : ι → K) :
    ∃ n : ℕ, ∀ i, (p : K) ^ n * x i ∈ O := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => ‖x i‖)).bddAbove
  have hp : 1 < (p : ℝ) := by exact_mod_cast (resChar K).property.one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hp
  refine ⟨n, fun i => ?_⟩
  rw [mem_integers, norm_mul, norm_pow, norm_resChar, inv_pow,
    inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans hp) _), mul_one]
  exact le_trans (hB ⟨i, rfl⟩) hn.le

variable [Fintype ι] [DecidableEq ι]

omit [LocalFld K] in
lemma coeMat_injective :
    Function.Injective ((integers K).subtype.mapMatrix (m := ι)) :=
  fun _ _ h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

lemma scale_matrix (X : Matrix ι ι K) :
    ∃ n : ℕ, ∃ T : Matrix ι ι O, (integers K).subtype.mapMatrix T = p ^ n • X := by
  obtain ⟨n, hn⟩ := exists_scale (fun t : ι × ι => X t.1 t.2)
  refine ⟨n, of (fun i j => ⟨_, hn (i,j)⟩), Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  rfl

lemma scaled_inverse (M : Matrix ι ι O) (h : IsUnit ((integers K).subtype.mapMatrix M)) :
    ∃ n : ℕ, ∃ T, M * T = p ^ n • 1 ∧ T * M = p ^ n • 1 := by
  obtain ⟨n, T, hT⟩ := scale_matrix (h.unit⁻¹).val
  refine ⟨n, T, coeMat_injective ?_, coeMat_injective ?_⟩
  · rw [map_mul, hT, map_nsmul, map_one, mul_smul_comm]
    exact congrArg _ (Units.mul_inv h.unit)
  · rw [map_mul, hT, map_nsmul, map_one, smul_mul_assoc]
    exact congrArg _ (Units.inv_mul h.unit)

end

lemma mapMatrix_proj {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) (s : Finset ι) :
    f.mapMatrix (proj s) = proj s := by
  ext i j
  simp [proj, diagonal_apply, apply_ite f]

namespace Sheet

variable {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
  {d : ℕ} (S : Sheet E G d)

lemma scaled_V :
    ∃ n : ℕ, ∃ T, S.V * T = S.ell ^ n • 1 ∧ T * S.V = S.ell ^ n • 1 :=
  scaled_inverse _ S.isUnit_V

lemma scaled_J :
    ∃ n : ℕ, ∃ T, S.J * T = S.ell ^ n • 1 ∧ T * S.J = S.ell ^ n • 1 :=
  scaled_inverse _ S.isUnit_J

variable {S}

lemma Fills.scaled {M : BoxMat d S.O} {s} (h : S.Fills M s) :
    ∃ n : ℕ, ∃ T, M * T = S.ell ^ n • proj s := by
  obtain ⟨X, hX⟩ := h.2
  obtain ⟨n, T, hT⟩ := scale_matrix X
  refine ⟨n, T, coeMat_injective ?_⟩
  rw [map_mul, hT, mul_smul_comm, map_nsmul, mapMatrix_proj]
  change S.ell ^ n • (S.ι.mapMatrix M * X) = _
  rw [hX]

end Sheet

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
