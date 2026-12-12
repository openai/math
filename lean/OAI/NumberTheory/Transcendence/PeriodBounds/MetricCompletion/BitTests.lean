module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Binary replica-bit insertion and fresh tests

API for finite-alphabet arenas. Copies are indexed by bit strings;
`refold j` inserts the new copy bit *after* the first `j` bits
(`j=0` means as the first bit).

See *Arithmetic estimates* §§D1–2 and E. The fields are properties of the
concrete stabilized model; not assumed as facts about arbitrary arenas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable [Digit]

/-- Additional arena structure in the stabilized replica model.

For saturation, `Saturated.split` is already the fresh swap bound;
including signs preserving the fresh base doesn't change that distance.
`split_swap` is the two-copy bound. Split conventions here swap the
*second* pair of registers. -/
class Fold (A : Arena) extends Saturated A.S where
  /-- Insert a replica bit (positions from 0). -/
  refold {X : Type} (j : ℕ) : A (X × X) ≃ A X

  split_swap {X Y : Type} (x : A (X × Y))
      (e : Equiv.Perm ((X × Y) × X × Y))
      (h : ∀ a b c d, e ((a,b),(c,d)) = ((a,d),(c,b))) :
      ∃ (u : A X) (v : A Y),
        dist x (u ⊠ v) ≤ dist (run e (x ⊠ x)) (x ⊠ x)

  dist_refold {X : Type} (j : ℕ) (x y : A (X × X)) :
      dist (refold j x) (refold j y) = dist x y / √2
  wMap_refold {X : Type} (j : ℕ) :
      WMap (refold (X := X) j)
  wMap_refold_symm {X : Type} (j : ℕ) :
      WMap (refold (X := X) j).symm

  refold_refold {X : Type} {i j : ℕ} (ij : i ≤ j) (x : A ((X × X) × X × X)) :
      refold i (refold j x) =
        refold (j+1) (refold i (run (Equiv.prodProdProdComm ..) x))
  refold_run {X Y : Type} (e : X ≃ Y) (j : ℕ) (x : A (X × X)) :
      refold j (run (Equiv.prodCongr e e) x) = run e (refold j x)
  refold_pack {X Y : Type} (j : ℕ) (x : A (X × X)) (y : A (Y × Y)) :
      refold j (run (Equiv.prodProdProdComm ..) (x ⊠ y)) =
        refold j x ⊠ refold j y
  tendsto_refold {X : Type} (x : A X) :
      Tendsto (fun j => refold j (x ⊠ x)) atTop (𝓝 x)

  refold_anchor (X : Type) [Alphabet X] (j : ℕ) (s : ℝ) :
      refold j (A.anchor (X × X) s) = A.anchor X s
  refold_read {X Y : Type} [Alphabet X] (f : X → Y) (j : ℕ) {s : ℝ} (h : 0 ≤ s) :
      refold j (A.read f s ⊠ A.read f s) = A.read f s
  length_refold {X : Type} (j : ℕ) (x : A (X × X)) :
      A.length (refold j x) = A.length x / 2
  lower_refold {X : Type} (j : ℕ) (x : A (X × X)) (l : ℝ) :
      Lower l (refold j x) ↔ Lower l x
  upper_refold {X : Type} [AddCommGroup X] (j : ℕ) (x : A (X × X)) (u : ℝ) :
      Upper u (refold j x) ↔ Upper u x

export Fold (refold split_swap dist_refold wMap_refold wMap_refold_symm
  refold_refold refold_run refold_pack tendsto_refold refold_anchor refold_read
  length_refold lower_refold upper_refold)

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
