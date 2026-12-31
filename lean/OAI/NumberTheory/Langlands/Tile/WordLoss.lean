module

public import OAI.NumberTheory.Langlands.Tile.Word
public import OAI.NumberTheory.Langlands.Tile.Patch
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries
import OAI.SetTheory.Langlands.QuasiFew

/-! Uniform carry bounds for word tiles. -/

public section

namespace OAI.NumberTheory.Langlands.Tile

open ArithmeticGeometry.Langlands SetTheory.Langlands

variable {E : Type} [Field E] [NumberField E]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  (c : Codec E K) (d : Codec E L)

theorem word_loss_le {t b} (ht : t ≤ b) :
    (word c ht).loss ≤ Real.log c.carry :=
  (c.fewAdd_shift t b).quasiLoss_le

theorem pair_loss_le (t s : ℕ) :
    (pair c d t s).loss ≤ Real.log c.carry := by
  have h : FewAdd 1 (fun x : Word K t => x) := .one (fun _ _ => rfl)
  have h' := h.pair (c.fewAdd_move d t s)
  rw [one_mul] at h'
  exact h'.quasiLoss_le

theorem pairRev_loss_le (t s : ℕ) :
    (pairRev c d t s).loss ≤ Real.log d.carry := by
  have h : FewAdd 1 (fun x : Word L s => x) := .one (fun _ _ => rfl)
  have h' := (d.fewAdd_move c s t).pair h
  rw [mul_one] at h'
  exact h'.quasiLoss_le

end OAI.NumberTheory.Langlands.Tile
