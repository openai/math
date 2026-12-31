module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clime
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort

/-!
# Fertile forts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

lemma Layer.fdim_two (O : Layer S) :
    O.fdim (2 * S.dim) = ((O.raw + S.dim : ℕ) : ℤ) := by
  rw [Layer.fdim, two_mul, Nat.cast_add, ← add_assoc, O.overhead_eq, Nat.cast_add]

variable [ClimeAPI S] [VistaAPI S] [LoftAPI S] [ChartedAPI R.k]

lemma Needle.Sound.fertile {O : Layer S} {hl T f N} {P : Needle O hl T f}
    (h : P.Sound N) (ht : P.farm.special.gd.Tiled) :
    P.farm.Fertile (2 * S.dim) :=
  h.climate.fertile O.fdim_two h.pure h.layer (by exact_mod_cast hl) ht h.proper_special

lemma Ordnance.Fort.Solid.fertile {A : Ordnance S} {f} {F : A.Fort f} (h : F.Solid)
    (i : F.I) : (F.X i).farm.Fertile (2 * S.dim) :=
  (F.X i).sound.fertile (h.policy.day i).tiled

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
