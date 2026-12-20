/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Torch

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth EC Square
namespace Keys

variable {E : Env} {j : Job E} {L : Type*} (a : Action j L)

lemma chip_ok (q : Board j) : Integral (mat a (chip j q)) := by
  classical
  intro i k
  rw [mat_chip]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma chip_ht [Finite L] (q : Board j) : rowHt (mat a (chip j q)) ≤ 0 := by
  classical
  let := Fintype.ofFinite L
  refine rowHt_le.mpr ⟨le_rfl, fun σ i => ?_⟩
  have eq (k : L) : i = a.go q k ↔ a.go (-q) i = k := by
    constructor
    · rintro rfl
      rw [← a.add, neg_add_cancel, a.zero]
    · rintro rfl
      rw [← a.add, add_neg_cancel, a.zero]
  simp [mat_chip, eq, apply_ite norm]

end Keys
namespace Torch

variable {z : Archive} (T : Torch z)

lemma pivot_ok (k : Steps z) : z.main.OkB (T.branch (T.pivot k)) := by
  standardize
  intro σ
  exact Pas.integral_bundle (fun i => Keys.chip_ok _ _)

lemma pivot_ht (k : Steps z) : z.main.htB (T.branch (T.pivot k)) = 0 := by
  refine le_antisymm ?_ (z.main.htB_nonneg _)
  unfold Params.htB
  apply div_nonpos_of_nonpos_of_nonneg _ (by trop)
  have l := (inferInstance : HFinite (Rest z))
  have s := (inferInstance : HFinite z.Spect)
  standardize with s l
  exact ciSup_le fun σ => Pas.rowHt_bundle le_rfl (fun i => Keys.chip_ht ..)

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
