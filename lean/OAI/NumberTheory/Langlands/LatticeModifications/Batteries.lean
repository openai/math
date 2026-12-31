module

public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! A rich pack: use every possible mass-one battery as a slot color. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Slots

universe u

theorem rich_pack [Slots.Kit.{u, u}]
    (N : Ac.{u}) [Abel N] [Tensor N] [Measured N] [TensorMeasured N] :
    ∃ (Ω : Type u) (M : PackOn (Slots.book Ω) N), M.Small (len N) ∧ M.Rich (len N) := by
  let Ω := {X : N // len N X = 1}
  obtain ⟨M, h⟩ := Slots.Kit.exists_pack (fun X : Ω => X.val)
  refine ⟨Ω, M, Slots.small M (len N).iso len_tObj (len_tUnit N) ?_, ?_⟩
  · intro x
    obtain ⟨i⟩ := h x
    exact ((len N).iso i).trans x.fst.property
  · intro X hX
    let x : Slot Ω := (⟨X, hX⟩, 0)
    obtain ⟨i⟩ := h x
    exact ⟨single x, ⟨i.symm⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications
