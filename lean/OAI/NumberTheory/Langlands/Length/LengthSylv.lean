module

public import OAI.NumberTheory.Langlands.SylvBasic
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Sylvester rank from length on an abelian category
-/

public section

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac
open bip

variable {C : Ac} [Abel C] {G : Type*} [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (ℓ : Length C G)

theorem rk_add_le_mid {X Y Z W : C} {a : Mor X Y} {f : Mor Y Z} {b : Mor Z W}
    (h : a ≫ₐ f ≫ₐ b = 0) : ℓ.rk (a ≫ₐ f) + ℓ.rk (f ≫ₐ b) ≤ ℓ.rk f := by
  rw [← ℓ.rk_seq_add f b, add_comm]
  apply add_le_add le_rfl
  apply ℓ.sb_mono
  exact le_inf (Mor.range_seq_le ..) (Mor.range_le_ker_iff.mpr (by rwa [Mor.seq_assoc]))

theorem isSylv : IsSylv ℓ.rk where
  zero := ℓ.rk_zero
  seq_left := ℓ.rk_seq_le_left
  seq_right := ℓ.rk_seq_le_right
  diag := ℓ.rk_map
  upper f t g := by
    have h : inl ≫ₐ bip.upper f t g ≫ₐ snd = 0 := by
      simp [bip.upper, Mor.add_seq]
    apply le_trans _ (ℓ.rk_add_le_mid h)
    apply add_le_add
    · simpa [bip.upper, Mor.seq_add] using ℓ.rk_seq_le_left (inl ≫ₐ bip.upper f t g) fst
    · simpa [bip.upper, Mor.add_seq] using ℓ.rk_seq_le_right inr (bip.upper f t g ≫ₐ snd)

end OAI.NumberTheory.Langlands.Length
