module

public import OAI.NumberTheory.Langlands.Shape.ShapeReorder
public import OAI.NumberTheory.Langlands.Shape.ShapeColumnKernel
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Reorder columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

variable [TensorExact C] {J : Type*} [Finite J]

theorem column_reorder (e : s.pos ≃ t.pos) (Z : t.pos → C) (i : s.pos)
    (p : Sb (copies J (Z (e i)))) :
    s.column (fun j => Z (e j)) i p =
      (bipro.map (fun _ : J => (s.reorder t e Z).hom)).pull (t.column Z (e i) p) := by
  obtain ⟨W, g, h⟩ := exists_presents (X := Z) (e i) p
  have h' : Presents (s := s) (X := fun j => Z (e j)) i p (fun j k => g j (e k)) :=
    ⟨h.active, fun _ hk => h.spectators _ (fun h => hk (e.injective h))⟩
  rw [h'.column, h.column, Sb.pull_ker_desc]
  simp only [← reorder_nat]
  exact (Sb.ker_desc_post _ (s.reorder t e W).hom_monic).symm

/-- Reordering, allowing changes at each slot as well. -/
theorem column_reorder_pull (e : s.pos ≃ t.pos) {Z : t.pos → C}
    (f : ∀ i, Mor (X i) (Z (e i))) (i : s.pos) (hf : ∀ j, j ≠ i → (f j).Monic)
    (p : Sb (copies J (Z (e i)))) :
    s.column X i ((bipro.map (fun _ : J => f i)).pull p) =
      (bipro.map (fun _ => s.map f ≫ₐ (s.reorder t e Z).hom)).pull (t.column Z (e i) p) := by
  rw [column_pull f i hf, column_reorder e Z, ← Mor.seq_pull, bipro.map_seq_map]

end OAI.NumberTheory.Langlands.Shape
