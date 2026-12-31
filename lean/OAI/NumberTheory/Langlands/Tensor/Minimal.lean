module

public import OAI.NumberTheory.Langlands.Tensor.MinimalAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.ComparisonCompact
import OAI.NumberTheory.Langlands.Tensor.Branching.Flatten
import OAI.NumberTheory.Langlands.Tensor.Limit

/-!
# Minimal prices

Existence and dilation homogeneity, among prices inducing a given
metric and respecting given comparisons.
-/

namespace OAI.NumberTheory.Langlands.Tensor

open Price

variable [PlacementAPI]

theorem dilation {X K} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Field K]
    {R : Comparisons K} {p : Price X K}
    (hp : p.ModularMinimal R) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (p.along (t • ·)).scale t⁻¹ = p := by
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht.1
  have b (x y : X) : dist (t • x) (t • y) = t * dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg ht.1.le]
  apply hp.minimal _ ((hp.respects.along _).scale ht'.le)
  · conv_rhs => rw [← p.along_id]
    refine Branching.radial_le hp.toLaw _ _ 0 ht ?_ ?_
    · intro x
      rw [hp.gap_eq, hp.gap_eq, ← b, smul_zero]
      rfl
    · intro x
      rw [hp.gap_eq, hp.gap_eq, id_eq, dist_zero_left, dist_comm, dist_eq_norm,
        show x - t • x = (1-t) • x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  · refine ⟨(hp.toLaw.along _).scale_trivial ht', ?_⟩
    intro x y
    rw [Branching.scale_gap_trivial _ ht', along_gap, hp.gap_eq, b,
      inv_mul_cancel_left₀ ht.1.ne']

public theorem minimalProof : ModularMinimalAPI where
  minimal {X K} _ _ {R p} hp res := by
    obtain ⟨q, le, mini⟩ := Branching.minimal_price
      ((isCompact_metricLaw X .trivial).isClosed.inter (isClosed_respects R)) ⟨hp, res⟩
    exact ⟨q, ⟨mini.1.1, mini.1.2, fun a b c => c.antisymm (mini.2 ⟨a, b⟩ c)⟩, le⟩
  homogeneous {X K} _ _ _ {R p} hp t ht := by
    rcases le_total t 1 with h|h
    · conv_rhs => rw [← dilation hp ⟨ht, h⟩]
      rw [scale_scale, mul_inv_cancel₀ ht.ne', scale_one]
    · conv_lhs => rw [← dilation hp ⟨inv_pos.mpr ht, inv_le_one_of_one_le₀ h⟩]
      rw [inv_inv, scale_along, along_along]
      rw [show ((t⁻¹ • ·) ∘ (t • ·)) = (id : X → X) by
        ext; simp [smul_smul, ht.ne'], along_id]

end OAI.NumberTheory.Langlands.Tensor
