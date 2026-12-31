module

public import OAI.NumberTheory.Langlands.Tile.Defs
public import OAI.NumberTheory.Langlands.HideDefs

/-!
# Difference bodies of tiles

Addition of lifts from a tile has carry lists. `loss` measures this
error. `patch` is the body of lift differences. `gain` is a scalar
expansion, similar to that used in the LT four-corner comparison.
-/

@[expose] public section
noncomputable section
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Tile

open Combinatorics.Langlands

variable {R P S : Type} [CommRing R] [CommRing P] [CommRing S]
variable (T : Tile R P S)

/-- Log number of possible carries. -/
def loss : ℝ := quasiLoss T.sec

theorem loss_nonneg : 0 ≤ T.loss := logSize_nonneg _

/-- Tile patch: all differences of lifts. -/
def patch : Body R where
  carrier := Set.range T.sec - Set.range T.sec
  zero_mem' := ⟨_, ⟨0,rfl⟩, _, ⟨0,rfl⟩, sub_self _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, hb, _, ha, (neg_sub ..).symm⟩

theorem coe_patch : (T.patch : Set R) = Set.range T.sec - Set.range T.sec := rfl

theorem sub_mem_patch (a b : P) : T.sec a - T.sec b ∈ T.patch :=
  ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩

theorem sec_mem_patch (a : P) : T.sec a ∈ T.patch := by
  simpa using T.sub_mem_patch a 0

def carries : Set R := {e | ∃ x y, T.sec (x + y) - T.sec x - T.sec y = e}

theorem carries_logSize : logSize T.carries = T.loss := rfl

theorem sec_sub_sec_mem (a b : P) :
    T.sec a - T.sec b - T.sec (a - b) ∈ T.carries :=
  ⟨b, a - b, by rw [add_sub_cancel]⟩

theorem logSize_sec : logSize (Set.range T.sec) = Real.log (Nat.card P) := by
  rw [← Set.image_univ, logSize_image, logSize_univ]
  exact (Function.LeftInverse.injective T.top_sec).injOn

section

variable [Finite R]

theorem le_patch_vol : Real.log (Nat.card P) ≤ T.patch.vol := by
  rw [← logSize_sec T]
  exact logSize_mono (by rintro _ ⟨x,rfl⟩; exact T.sec_mem_patch x)

theorem patch_vol_le : T.patch.vol ≤ Real.log (Nat.card P) + T.loss := by
  rw [← logSize_sec T, ← carries_logSize T]
  refine le_trans (logSize_mono ?_) (logSize_add_le ..)
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
  exact ⟨_,⟨_,rfl⟩,_,T.sec_sub_sec_mem a b,add_sub_cancel ..⟩

theorem patch_err_le : T.patch.err ≤ 2 * T.loss := by
  have h : ((T.patch + T.patch : Body R) : Set R) ⊆
      (T.patch : Set R) + (T.carries - T.carries) := by
    rintro _ ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_, T.sub_mem_patch (a + c) (b + d), _,
      ⟨_, ⟨b,d,rfl⟩, _, ⟨a,c,rfl⟩, rfl⟩, ?_⟩
    change T.sec (a + c) - T.sec (b + d) + ((T.sec (b + d) - T.sec b - T.sec d) -
      (T.sec (a + c) - T.sec a - T.sec c)) = (T.sec a - T.sec b) + (T.sec c - T.sec d)
    abel
  rw [Body.err, Body.drift, sub_le_iff_le_add', two_mul, ← carries_logSize]
  exact (logSize_mono h).trans ((logSize_add_le ..).trans (add_le_add le_rfl (logSize_sub_le ..)))

end

variable {P' S' : Type} [CommRing P'] [CommRing S']
variable (T' : Tile R P' S')

/-- Gain in log-size, adding scaled differences of tile T to differences of T'. -/
def gain (z : R) : ℝ := (T.patch.push (AddMonoidHom.mulLeft z)).drift T'.patch

theorem gain_eq (z : R) :
    T.gain T' z = logSize (((z * ·) '' (T.patch : Set R)) + (T'.patch : Set R)) - T'.patch.vol := by
  rw [gain, Body.drift, Body.vol, Body.coe_add, Body.coe_push]
  rfl

end OAI.NumberTheory.Langlands.Tile
