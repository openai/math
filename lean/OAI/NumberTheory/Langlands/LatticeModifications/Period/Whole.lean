module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma whole_lin_iff {K : Type} [NormedField K] [IsUltrametricDist K] (g : GL ι K) :
    Whole g ↔ ∀ x, ‖x‖ ≤ 1 → ‖lin g x‖ ≤ 1 := by
  constructor
  · intro h x hx
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change ‖∑ k, g i k * x k‖ ≤ 1
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun k _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h i k)).trans ((norm_le_pi_norm x k).trans hx)
  · intro h i j
    have := h (Pi.single j 1) (by rw [Pi.norm_single, norm_one])
    rw [lin_apply, Matrix.mulVec_single, pi_norm_le_iff_of_nonneg zero_le_one] at this
    simpa using this i

lemma lat_le_iff_whole (g h : GL ι ℚ_[p]) : lat g ≤ lat h ↔ Whole (h⁻¹ * g) := by
  have mul x : (lin h).symm (lin g x) = lin (h⁻¹ * g) x :=
    Matrix.mulVec_mulVec _ _ _
  change (∀ x, x ∈ lat g → x ∈ lat h) ↔ _
  rw [(lin g).surjective.forall, whole_lin_iff]
  simp only [mem_lat, LinearEquiv.symm_apply_apply, mul]

lemma same_iff_lat_eq (g h : GL ι ℚ_[p]) : Same g h ↔ lat g = lat h := by
  rw [Same, ← lat_le_iff_whole, ← lat_le_iff_whole, and_comm, le_antisymm_iff]

end OAI.NumberTheory.Langlands.LatticeModifications.Period
