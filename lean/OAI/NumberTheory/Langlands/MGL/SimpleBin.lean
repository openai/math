module

public import OAI.NumberTheory.Langlands.MGL.Two
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Superdiagonal sum on a binary radical
-/

public section
namespace OAI.NumberTheory.Langlands.MGL

variable {R : Type} [CommRing R] {a b n : ℕ} (h : a + b = n)

lemma unipotent_bin_entry_eq_zero {u : MGL n R} (hu : u ∈ (Blocks.bin a b h).unipotent R)
    {i j : Fin n} (hij : i.val+1 = j.val) (hi : i.val+1 ≠ a) :
    u.val i j = 0 := by
  have e : (Blocks.bin a b h).idx j = (Blocks.bin a b h).idx i := by
    rw [Bool.eq_iff_iff, Blocks.idx_bin_eq_true, Blocks.idx_bin_eq_true]
    omega
  rw [((Blocks.bin a b h).mem_unipotent.mp hu) e.le, Matrix.one_apply, ite_eq_right (by omega)]

lemma simpleSum_unipotent_bin {u : MGL n R} (hu : u ∈ (Blocks.bin a b h).unipotent R)
    (i j : Fin n) (hi : i.val+1 = a) (hj : j.val = a) :
    simpleSum u = u.val i j := by
  rw [simpleSum, Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j, ite_eq_left (by omega)]
    exact fun _ _ => ite_eq_right (by omega)
  · intro k hk
    refine Finset.sum_eq_zero fun l _ => ?_
    split
    · exact unipotent_bin_entry_eq_zero h hu ‹_› (by omega)
    · rfl

lemma simpleSum_rad₂ (X : Matrix (Fin a) (Fin b) R)
    (i : Fin a) (j : Fin b) (hi : i.val+1 = a) (hj : j.val = 0) :
    simpleSum (rad₂ a b h X) = X i j := by
  rw [simpleSum_unipotent_bin h (rad₂_mem_unipotent h X)
    ((Blocks.bin a b h).coord false i) ((Blocks.bin a b h).coord true j)]
  · exact congrArg (fun A : Matrix (Fin a) (Fin b) R => A i j) (slice_rad₂_ur h X)
  · rw [Blocks.coord_bin_false]; exact hi
  · rw [Blocks.coord_bin_true]
    change a + j.val = a
    rw [hj, Nat.add_zero]

lemma rad₂_mem_unip (X : Matrix (Fin a) (Fin b) R) :
    rad₂ a b h X ∈ unip n R :=
  (Blocks.bin a b h).unipotent_le_unip (rad₂_mem_unipotent ..)

end OAI.NumberTheory.Langlands.MGL
