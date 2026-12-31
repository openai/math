module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! An iteration order with countably-complete tail filter. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open Ordinal Filter

abbrev Stages : Type := (ω_ 1).ToType

scoped instance : OrderBot Stages := by
  letI : Nonempty Stages := ⟨ToType.mk ⟨0,omega_pos _⟩⟩
  exact WellFoundedLT.toOrderBot Stages

scoped instance : NoMaxOrder Stages := by
  unfold Stages
  rw [← Cardinal.ord_aleph]
  exact Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph _)

scoped instance : CountableInterFilter (atTop (α := Stages)) where
  countable_sInter_mem S h f := by
    let := h.to_subtype
    choose a ha using fun s : S => mem_atTop_sets.mp (f _ s.2)
    let e : Set.Iio (ω_ 1) ≃o Stages := ToType.mk
    let g s := e.symm (a s)
    let b : Set.Iio (ω_ 1) :=
      ⟨⨆ s, (g s).1, iSup_lt_omega_one fun s => (g s).2⟩
    refine mem_atTop_sets.mpr ⟨e b,fun t ht _ hs => ha ⟨_,hs⟩ _ (le_trans ?_ ht)⟩
    rw [← e.symm_apply_le]
    exact le_ciSup (f := fun s => (g s).1) bddAbove_of_small _

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
