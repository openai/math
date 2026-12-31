module

public import OAI.NumberTheory.Langlands.SG
import OAI.NumberTheory.Langlands.SGBasic

/-! One-leg associator moves and coherence with the unit. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GA

open scoped SG

variable {G : SG} {X X' Y Y' Z Z' : G}

theorem assoc_nat₁ (f : GA X X') (Y Z : G) :
    (f ⊗₉ id Y) ⊗₉ id Z ≫₉ assoc X' Y Z = assoc X Y Z ≫₉ f ⊗₉ id (Y ⋄₉ Z) := by
  rw [assoc_nat, tensor_id]

theorem assoc_nat₂ (X : G) (g : GA Y Y') (Z : G) :
    (id X ⊗₉ g) ⊗₉ id Z ≫₉ assoc X Y' Z = assoc X Y Z ≫₉ id X ⊗₉ g ⊗₉ id Z :=
  assoc_nat _ _ _

theorem assoc_nat₃ (X Y : G) (h : GA Z Z') :
    id (X ⋄₉ Y) ⊗₉ h ≫₉ assoc X Y Z' = assoc X Y Z ≫₉ id X ⊗₉ id Y ⊗₉ h := by
  rw [← assoc_nat, tensor_id]

theorem cancel_one_left {f g : GA X Y} (h : id G.one ⊗₉ f = id G.one ⊗₉ g) : f = g := by
  rw [← cancel_left (lUnit X), ← lUnit_nat, h, lUnit_nat]

theorem cancel_one_right {f g : GA X Y} (h : f ⊗₉ id G.one = g ⊗₉ id G.one) : f = g := by
  rw [← cancel_left (rUnit X), ← rUnit_nat, h, rUnit_nat]

theorem assoc_lUnit (X Y : G) :
    assoc G.one X Y ≫₉ lUnit (X ⋄₉ Y) = lUnit X ⊗₉ id Y := by
  apply cancel_one_left
  -- Cancel an extended common prefix, then pentagon.
  apply (cancel_left (assoc G.one (G.one ⋄₉ X) Y)).mp
  apply (cancel_left (assoc G.one G.one X ⊗₉ id Y)).mp
  rw [id_tensor_seq, ra₉% pentagon]
  rw [triangle, ← assoc_nat₁]
  rw [← assoc_nat₂ _ (lUnit X)]
  rw [← seq_assoc _ ((id _ ⊗₉ lUnit X) ⊗₉ _), ← seq_tensor_id, triangle]

theorem assoc_rUnit (X Y : G) :
    assoc X Y G.one ≫₉ id X ⊗₉ rUnit Y = rUnit (X ⋄₉ Y) := by
  apply cancel_one_right
  apply (cancel_right (assoc X Y G.one)).mp
  rw [seq_tensor_id, seq_assoc, assoc_nat₂, ← triangle Y, id_tensor_seq,
    ra₉% pentagon, ← assoc_nat₃, ← seq_assoc _ (id _ ⊗₉ lUnit _), triangle]

theorem lUnit_one : lUnit G.one = rUnit G.one := by
  have h : id G.one ⊗₉ lUnit G.one = lUnit (G.one ⋄₉ G.one) :=
    (cancel_right (lUnit G.one)).mp (lUnit_nat _)
  apply cancel_one_right
  rw [← assoc_lUnit, ← h, triangle]

theorem braid_lUnit (X : G) :
    braid X G.one ≫₉ lUnit X = rUnit X := by
  apply cancel_one_right
  apply (cancel_right (braid X G.one)).mp
  rw [seq_tensor_id, seq_assoc, ← ra₉% assoc_lUnit X, ← lUnit_nat]
  rw [← ra₉% hexagon, assoc_lUnit]
  rw [← braid_nat (id X) (lUnit G.one), ra₉% triangle]

theorem braid_rUnit (X : G) :
    braid G.one X ≫₉ rUnit X = lUnit X := by
  rw [← braid_lUnit, symmetry_assoc]

end OAI.NumberTheory.Langlands.GA
