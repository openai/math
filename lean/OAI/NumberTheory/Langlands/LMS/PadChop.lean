module

public import OAI.NumberTheory.Langlands.PadDefs
public import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Pad descent by clipping -/

public section
namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C]

theorem pad_of_bounded (S : LMS C) (A B : Row C)
    (hp : ∀ x : S (A * B), IsScalarBound 0 x →
      S.act (.padFlip A B) (S.mul x 0) = S.mul x 0 → ∃ y, x = S.mul y 0) :
    S.Pad A B := by
  intro x hx
  suffices h : x ∈ Set.range (fun y => S.mul y 0) from ⟨_,h.choose_spec.symm⟩
  refine (S.isometry_mul_left A (0 : S B)).isClosedEmbedding.isClosed_range.mem_of_tendsto
    (tendsto_chop 0 x) (.of_forall fun t => ?_)
  have hk : S.act (.padFlip A B) (S.mul (chop 0 x t) 0) = S.mul (chop 0 x t) 0 := by
    simp [chop,mul_sup_left,mul_inf_left,shift_mul,S.act_sup,S.act_inf,S.act_shift,hx]
  obtain ⟨y,hy⟩ := hp _ (isScalarBound_chop ..) hk
  exact ⟨_,hy.symm⟩

end OAI.NumberTheory.Langlands.LMS
