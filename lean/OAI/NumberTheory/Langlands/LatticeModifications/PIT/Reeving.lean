module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lash
public import OAI.NumberTheory.Langlands.LatticeModifications.PaintSwap
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Entries in a lashed chest

When adding a battery to a chest as spectator, cells reeve (factor-swap
conjugated whiskering). In particular to check squares with two diagonal
families it suffices to check the reeved square on each pair of indices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I J : Type} [Fintype I] [Fintype J]

namespace Cable

variable {C : Ac.{0}} {X X' : I → C} {Y Y' : J → C} {x x' y y' : C}
variable (a : Cable X x) (b : Cable Y y)

def cell (f : Mor x y) (i j) : Mor (X i) (Y j) :=
  a.incl i ≫ₐ f ≫ₐ b.proj j

theorem ext_cell {f g : Mor x y} (h : ∀ i j, a.cell b f i j = a.cell b g i j) : f = g := by
  refine a.ext_out fun i => b.ext_in fun j => ?_
  rw [Mor.seq_assoc,Mor.seq_assoc]
  exact h i j

def table (f : ∀ i j, Mor (X i) (Y j)) : Mor x y :=
  ∑ i, a.proj i ≫ₐ ∑ j, f i j ≫ₐ b.incl j

theorem incl_table (f : ∀ i j, Mor (X i) (Y j)) (i) :
    a.incl i ≫ₐ a.table b f = ∑ j, f i j ≫ₐ b.incl j := by
  rw [table,Mor.seq_sum,Fintype.sum_eq_single i]
  · rw [← Mor.seq_assoc,a.diag,Mor.aid_seq]
  · intro k n
    rw [← Mor.seq_assoc,a.off (Ne.symm n),Mor.zero_seq]

theorem cell_table (f : ∀ i j, Mor (X i) (Y j)) (i j) :
    a.cell b (a.table b f) i j = f i j := by
  rw [cell,← Mor.seq_assoc, incl_table, Mor.sum_seq,Fintype.sum_eq_single j]
  · rw [Mor.seq_assoc,b.diag,Mor.seq_aid]
  · intro k n
    rw [Mor.seq_assoc,b.off n,Mor.seq_zero]

def Diagonal (a' : Cable X' x') (f : ∀ i, Mor (X i) (X' i)) (g : Mor x x') :=
  ∀ i, a.incl i ≫ₐ g = f i ≫ₐ a'.incl i

def insert (a' : Cable X' x') (f : ∀ i, Mor (X i) (X' i)) :=
  ∑ i, a.proj i ≫ₐ f i ≫ₐ a'.incl i

theorem diagonal_insert (a' : Cable X' x') (f : ∀ i, Mor (X i) (X' i)) :
    a.Diagonal a' f (a.insert a' f) := by
  intro i
  rw [insert,Mor.seq_sum,Fintype.sum_eq_single i]
  · rw [← Mor.seq_assoc,a.diag,Mor.aid_seq]
  · intro k n
    rw [← Mor.seq_assoc,a.off (Ne.symm n),Mor.zero_seq]

namespace Diagonal

variable {a b} {a' : Cable X' x'} {b' : Cable Y' y'}
variable {A : Mor x x'} {B : Mor y y'}
variable {f : ∀ i, Mor (X i) (X' i)} {g : ∀ j, Mor (Y j) (Y' j)} (h : a.Diagonal a' f A)
include h

theorem eq (i) : a.cell a' A i i = f i := by
  rw [cell,← Mor.seq_assoc,h i,Mor.seq_assoc,a'.diag,Mor.seq_aid]

theorem ne {i j} (n : i ≠ j) : a.cell a' A i j = 0 := by
  rw [cell,← Mor.seq_assoc,h i,Mor.seq_assoc,a'.off n,Mor.seq_zero]

theorem square (k : b.Diagonal b' g B) {L : Mor x y} {R : Mor x' y'}
    (comm : ∀ i j, a.cell b L i j ≫ₐ g j = f i ≫ₐ a'.cell b' R i j) :
    L ≫ₐ B = A ≫ₐ R := by
  apply a.ext_cell b'
  intro i j
  simp only [cell,Mor.seq_assoc]
  rw [(b.proj_iff _ _ _).mpr k j, raₐ% h i]
  simpa only [cell,Mor.seq_assoc] using comm i j

end Diagonal
end Cable

variable {B : Bench} {X X' D : I → B.N} {Y Y' D' : J → B.N} {x x' y y' : B.N}

namespace Chest

open CategoryTheory.Langlands

variable (a : Chest B X D x) (b : Chest B Y D' y)
variable (a' : Chest B X' D x') (b' : Chest B Y' D' y')

abbrev grid := a.cable.map B.F

theorem diagonal_send (f : ∀ i, Mor (X i) (X' i)) :
    a.grid.Diagonal a'.grid (fun i => B.A.wr (B.F.map (f i)) (D i)) (B.F.map (a.send a' f)) := by
  intro i
  change B.F.map _ ≫ₐ _ = _ ≫ₐ B.F.map _
  rw [← B.F.map_seq, incl_send, B.F.map_seq, ← B.A.wr_passive]

theorem reeve (L : B.Arr x y) (E : B.N) (i j) :
    (a.lash E).grid.cell (b.lash E).grid (B.A.wr L E) i j =
      Payload.reeve B.A (a.grid.cell b.grid L i j) E := by
  change B.F.map ((tSwapRight ..).hom ≫ₐ a.cable.incl i ▷ₐ E) ≫ₐ
    B.A.wr L E ≫ₐ B.F.map (b.cable.proj j ▷ₐ E ≫ₐ (tSwapRight ..).inv) =
    Payload.reeve B.A (B.F.map (a.cable.incl i) ≫ₐ L ≫ₐ B.F.map (b.cable.proj j)) E
  simp only [B.F.map_seq, Payload.reeve, B.A.wr_seq, B.A.wr_passive, Mor.seq_assoc]

theorem lash_square (E : B.N)
    (f : ∀ i, Mor (X i ⊗ₒ E) (X' i ⊗ₒ E))
    (g : ∀ j, Mor (Y j ⊗ₒ E) (Y' j ⊗ₒ E))
    {L : B.Arr x y} {R : B.Arr x' y'}
    (comm : ∀ i j,
      Payload.reeve B.A (a.grid.cell b.grid L i j) E ≫ₐ B.A.wr (B.F.map (g j)) (D' j) =
        B.A.wr (B.F.map (f i)) (D i) ≫ₐ Payload.reeve B.A (a'.grid.cell b'.grid R i j) E) :
    B.A.wr L E ≫ₐ B.F.map ((b.lash E).send (b'.lash E) g) =
      B.F.map ((a.lash E).send (a'.lash E) f) ≫ₐ B.A.wr R E := by
  apply Cable.Diagonal.square (diagonal_send _ _ _) (diagonal_send _ _ _)
  intro i j
  rw [reeve,reeve]
  exact comm i j

def broadcast (f : ∀ i, B.Arr (X i) (X' i)) : B.Arr x x' :=
  a.grid.insert a'.grid (fun i => B.A.wr (f i) (D i))

theorem diagonal_broadcast (f : ∀ i, B.Arr (X i) (X' i)) :
    a.grid.Diagonal a'.grid (fun i => B.A.wr (f i) (D i)) (a.broadcast a' f) :=
  a.grid.diagonal_insert _ _

theorem signal_broadcast (p : Lamp B) (f : ∀ i, B.Arr (X i) (X' i)) :
    a.Signal a' p (fun i => p.eye.map (f i)) (p.eye.map (a.broadcast a' f)) := by
  intro i
  change p.eye.eval.map _ ≫ₐ _ = _ ≫ₐ p.eye.eval.map _
  rw [← p.eye.map_passive, ← p.eye.map_seq]
  have h : B.F.map (a.cable.incl i) ≫ₐ a.broadcast a' f =
      B.A.wr (f i) (D i) ≫ₐ B.F.map (a'.cable.incl i) := a.diagonal_broadcast a' f i
  rw [h,p.eye.map_seq,p.eye.map_wr,p.eye.map_passive]

end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
