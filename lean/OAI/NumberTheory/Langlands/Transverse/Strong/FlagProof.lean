module

public import OAI.NumberTheory.Langlands.Transverse.Flag
public import OAI.NumberTheory.Langlands.Transverse.DummyLengths
public import OAI.NumberTheory.Langlands.Transverse.DummyProj
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Flag by dummy width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

theorem Strong.flagged (h : Strong (len C)) (tails : Tails (len C)) :
    Flagged (len C) := by
  intro X
  obtain ⟨Y,hy,D,anti,hD⟩ := dummy_lengths tails (h.all_sizes _ (by norm_num)) X
  apply ((h.projectsAll X Y).and (batteryFilter.mass _)).mono
  rintro W ⟨⟨f,hf⟩,hw⟩
  refine ⟨⟨fun t => (D t).quot ⊗ₒ W,
    fun t => f ≫ₐ (D t).proj ▷ₐ W⟩, hw, ?_, ?_, ?_⟩
  · intro t
    change len C ((D t).quot ⊗ₒ W) = _
    rw [len_tObj, hw, mul_one]
    have eq := (len C).sb_add_quot (D t)
    rw [hy,(hD t).1] at eq
    exact add_left_cancel (eq.trans (sub_add_cancel ..).symm)
  · intro t
    obtain ⟨B,hb⟩ := (hD t).2
    rw [show len C ((D t).quot ⊗ₒ W) = len C (D t).quot by rw [len_tObj, hw, mul_one]]
    exact hf.2 _ _ hb
  · intro s t st
    refine ⟨Sb.quotOfLE (anti st) ▷ₐ W, ?_⟩
    change (f ≫ₐ (D t).proj ▷ₐ W) ≫ₐ _ = _
    rw [Mor.seq_assoc, ← wr_seq, Sb.proj_quotOfLE]

end OAI.NumberTheory.Langlands.Transverse
