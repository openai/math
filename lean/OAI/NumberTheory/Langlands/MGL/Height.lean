module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Local matrix height

An elementary height using sup norms, not raised to any power even over
a higher-degree field. Mainly for archimedean GL representations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {K : Type} [NormedField K]

lemma sup_norm_mul_le {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (A : Matrix ι κ K) (B : Matrix κ σ K) :
    ‖A * B‖ ≤ Fintype.card κ * (‖A‖ * ‖B‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply, ← nsmul_eq_mul, ← Finset.card_univ]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ (fun k _ =>
    (norm_mul ..).trans_le (mul_le_mul
      A.norm_entry_le_entrywise_sup_norm
      B.norm_entry_le_entrywise_sup_norm
      (norm_nonneg _) (norm_nonneg _))))

variable (g h : MGL n K)

/-- Maximum of 1 and sup norms of `g`, `g⁻¹`. -/
def localHeight (g : MGL n K) : ℝ := max 1 (max ‖g.val‖ ‖(g⁻¹).val‖)

@[fun_prop]
lemma continuous_localHeight : Continuous (localHeight (n := n) (K := K)) :=
  continuous_const.max <| Units.continuous_val.norm.max <|
    (Units.continuous_val.comp (continuous_inv : Continuous (_ : MGL n K → MGL n K))).norm

lemma one_le_localHeight : 1 ≤ localHeight g := le_max_left ..

lemma localHeight_pos : 0 < localHeight g := lt_of_lt_of_le zero_lt_one (one_le_localHeight _)

lemma localHeight_nonneg : 0 ≤ localHeight g := (localHeight_pos g).le

lemma norm_le_localHeight : ‖g.val‖ ≤ localHeight g :=
  (le_max_left ..).trans (le_max_right ..)

lemma entry_le_localHeight (i j : Fin n) : ‖g.val i j‖ ≤ localHeight g :=
  (g.val.norm_entry_le_entrywise_sup_norm).trans (norm_le_localHeight _)

@[simp]
lemma localHeight_inv : localHeight g⁻¹ = localHeight g := by
  rw [localHeight, localHeight, inv_inv, max_comm ‖g.val‖]

@[simp]
lemma localHeight_transpose : localHeight (transpose g) = localHeight g := by
  rw [localHeight, localHeight, ← transpose_inv]
  simp only [val_transpose, Matrix.norm_transpose]

@[simp]
lemma localHeight_contragredient : localHeight (contragredient g) = localHeight g := by
  rw [contragredient_apply, localHeight_transpose, localHeight_inv]

lemma localHeight_le_iff {c : ℝ} :
    localHeight g ≤ c ↔ 1 ≤ c ∧ ‖g.val‖ ≤ c ∧ ‖(g⁻¹).val‖ ≤ c := by
  simp only [localHeight, max_le_iff]

@[simp]
lemma localHeight_one : localHeight (1 : MGL n K) = 1 := by
  refine le_antisymm ?_ (one_le_localHeight _)
  rw [localHeight_le_iff, inv_one, and_self]
  refine ⟨le_rfl, (Matrix.norm_le_iff zero_le_one).2 fun i j => ?_⟩
  by_cases hij : i = j <;> simp [hij]


lemma localHeight_mul_le :
    localHeight (g * h) ≤ ((n : ℝ) + 1) * (localHeight g * localHeight h) := by
  have hf (x y : MGL n K) :
      ‖(x * y).val‖ ≤ ((n : ℝ) + 1) * (localHeight x * localHeight y) := by
    refine (sup_norm_mul_le ..).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (mul_le_mul (norm_le_localHeight _) (norm_le_localHeight _) (norm_nonneg _)
        (localHeight_nonneg _))
      (by positivity) (by positivity)
  rw [localHeight_le_iff, mul_inv_rev]
  refine ⟨one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity))
    (one_le_mul_of_one_le_of_one_le (one_le_localHeight _) (one_le_localHeight _)), hf g h, ?_⟩
  exact (hf _ _).trans_eq (by rw [localHeight_inv, localHeight_inv, mul_comm (localHeight h)])

lemma localHeight_diag (a : Fin n → Kˣ) :
    localHeight (diag a) =
      max 1 (max ‖fun i => (a i).val‖ ‖fun i => ((a i)⁻¹).val‖) := by
  rw [localHeight, ← map_inv, val_diag, val_diag, Matrix.norm_diagonal, Matrix.norm_diagonal]
  rfl

lemma isCompact_localHeight_le [ProperSpace K] (c : ℝ) :
    IsCompact {x : MGL n K | localHeight x ≤ c} := by
  have h : IsCompact (Metric.closedBall (0 : Matrix (Fin n) (Fin n) K) c) :=
    ProperSpace.isCompact_closedBall (0 : Fin n → Fin n → K) c
  have hp := h.prod
    (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage h)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage hp).of_isClosed_subset
    (isClosed_le continuous_localHeight continuous_const) ?_
  intro x hx
  obtain ⟨-,h₁,h₂⟩ := (localHeight_le_iff x).mp hx
  change x.val ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) K) c ∧
    (x⁻¹).val ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) K) c
  simpa only [Metric.mem_closedBall, dist_zero_right] using And.intro h₁ h₂

end OAI.NumberTheory.Langlands.MGL
