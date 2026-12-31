module

public import OAI.NumberTheory.Langlands.ObsDefs
public import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Kernel transfer on regular arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SpMap

open scoped Ac


variable {C : Ac} {S T : PP C} (o : SpMap S.toRawPP T.toRawPP)
  {X Y : C} {f : Mor X Y} {g : Mor Y X}

theorem sp_pre_bot_regular (h : f ≫ₐ g ≫ₐ f = f) :
    o.sp (S.pre f ⊥) = T.pre f ⊥ := by
  apply le_antisymm
  · rw [← T.map_le_iff]
    exact (o.inc _ (S.map_le_iff.mpr le_rfl)).trans (le_of_eq o.sp_bot)
  · let p := aid X - f ≫ₐ g
    have hs : S.map p ⊤ ≤ S.pre f ⊥ := by
      rw [← S.map_le_iff, ← S.map_seq,
        show p ≫ₐ f = 0 by dsimp [p]; rw [Mor.sub_seq, Mor.seq_assoc, Mor.aid_seq, h, sub_self],
        S.map_zero]
    have hh := o.inc _ hs
    rw [o.sp_top] at hh
    apply le_trans _ hh
    have hh' : T.map (f ≫ₐ g) (T.pre f ⊥) ≤ (⊥ : T.pred X) := by
      rw [T.map_le_iff, T.pre_seq]
      exact T.pre_mono _ bot_le
    calc
      _ = T.map (p + f ≫ₐ g) (T.pre f ⊥) := by rw [sub_add_cancel, T.map_aid]
      _ ≤ _ := (T.map_add_le ..).trans (sup_le (T.map_mono _ le_top) (hh'.trans bot_le))

end OAI.NumberTheory.Langlands.SpMap
