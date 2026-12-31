module

public import OAI.NumberTheory.Langlands.SG
import OAI.NumberTheory.Langlands.SGBasic
import OAI.NumberTheory.Langlands.GA.SGUnit

/-!
# Local identities for the coherence proof

Move an `A` to the far left. If it is under the left side of a product,
use associativity. If under the right side, use `shift`. Show these
moves commute appropriately with the elementary coherence maps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GA

open scoped SG

variable {G : SG} {X X' Y Y' Z : G}

def shift (X A Y : G) : GA (X ⋄₉ A ⋄₉ Y) (A ⋄₉ X ⋄₉ Y) :=
  (assoc X A Y).inv ≫₉ braid X A ⊗₉ id Y ≫₉ assoc A X Y

theorem assoc_shift (X A Y : G) :
    assoc X A Y ≫₉ shift X A Y = braid X A ⊗₉ id Y ≫₉ assoc A X Y := by
  simp [shift]

theorem shift_nat (A : G) (f : GA X X') (g : GA Y Y') :
    f ⊗₉ id A ⊗₉ g ≫₉ shift X' A Y' =
    shift X A Y ≫₉ id A ⊗₉ f ⊗₉ g := by
  apply (cancel_left (assoc X A Y)).mp
  rw [← ra₉% assoc_nat, assoc_shift, ra₉% assoc_shift, ← assoc_nat]
  rw [← ra₉% tensor_seq, braid_nat, seq_id, ← ra₉% tensor_seq _ _ (id _)]

theorem shift_hex (X A Y : G) :
    shift X A Y ≫₉ id A ⊗₉ braid X Y =
    braid X (A ⋄₉ Y) ≫₉ assoc A Y X := by
  rw [← cancel_left (assoc X A Y), ra₉% assoc_shift, hexagon]

theorem shift_pent_mid (X A Y Z : G) :
    shift X A Y ⊗₉ id Z ≫₉ assoc A (X ⋄₉ Y) Z ≫₉ id A ⊗₉ assoc X Y Z =
    assoc X (A ⋄₉ Y) Z ≫₉ id X ⊗₉ assoc A Y Z ≫₉ shift X A (Y ⋄₉ Z) := by
  apply (cancel_left (assoc X A Y ⊗₉ id Z)).mp
  rw [← ra₉% seq_tensor_id, assoc_shift, ra₉% seq_tensor_id, pentagon,
    ra₉% pentagon, assoc_shift, ra₉% assoc_nat₁]

theorem shift_lUnit (A X : G) :
    shift G.one A X ≫₉ id A ⊗₉ lUnit X = lUnit (A ⋄₉ X) := by
  rw [← cancel_left (assoc G.one A X), ra₉% assoc_shift, triangle,
    ← seq_tensor_id, braid_rUnit, assoc_lUnit]

theorem shift_hex' (X Y A : G) :
    braid (X ⋄₉ Y) A =
    assoc X Y A ≫₉ id X ⊗₉ braid Y A ≫₉ shift X A Y := by
  apply (cancel_left (braid A (X ⋄₉ Y))).mp
  apply (cancel_left (assoc A X Y)).mp
  rw [symmetry, seq_id, ra₉% hexagon, ← ra₉% id_tensor_seq, symmetry,
    tensor_id, id_seq, assoc_shift, ← ra₉% seq_tensor_id, symmetry, tensor_id, id_seq]

theorem shift_pent_end (X Y A Z : G) :
    shift (X ⋄₉ Y) A Z ≫₉ id A ⊗₉ assoc X Y Z =
    assoc X Y (A ⋄₉ Z) ≫₉ id X ⊗₉ shift Y A Z ≫₉ shift X A (Y ⋄₉ Z) := by
  apply (cancel_left (assoc (X ⋄₉ Y) A Z)).mp
  rw [ra₉% assoc_shift, shift_hex', ra₉% seq_tensor_id, ra₉% seq_tensor_id,
    shift_pent_mid, ra₉% assoc_nat₂, ← ra₉% pentagon]
  rw [← ra₉% id_tensor_seq, ← assoc_shift, ra₉% id_tensor_seq]

theorem shift_hex'' (X A Y : G) :
    assoc A Y X ≫₉ id A ⊗₉ braid Y X =
    braid (A ⋄₉ Y) X ≫₉ shift X A Y := by
  apply (cancel_left (braid X (A ⋄₉ Y))).mp
  rw [symmetry_assoc, ← ra₉% shift_hex, ← id_tensor_seq, symmetry, tensor_id, seq_id]

end OAI.NumberTheory.Langlands.GA
