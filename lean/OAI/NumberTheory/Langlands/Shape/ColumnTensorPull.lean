module

public import OAI.NumberTheory.Langlands.Shape.ColumnTensor

/-!
# Tensoring columns commutes with restricting the active argument and with restricting spectators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C]

variable [TensorExact C] {J : Type*} [Finite J] {A B D E : C}

theorem tRightColumns_pull (f : Mor A B) {g : Mor D E} (h : g.Monic)
    (p : Sb (copies J B)) :
    (bipro.map (fun _ => f ⊗ₐ g)).pull ((tRight E).columns p) =
      (tRight D).columns ((bipro.map (fun _ => f)).pull p) := by
  obtain ⟨W, k, rfl⟩ := p.exists_ker_desc
  have hm : (aid E).Monic := by intro a b h; simpa using h
  rw [Sb.pull_ker_desc, tRight_columns_ker_desc _ h,
    tRight_columns_ker_desc k hm, Sb.pull_ker_desc]
  simp only [← tMap_seq, Mor.seq_aid]

theorem tLeftColumns_pull (g : Mor D E) {f : Mor A B} (h : f.Monic)
    (p : Sb (copies J E)) :
    (bipro.map (fun _ => f ⊗ₐ g)).pull ((tLeft B).columns p) =
      (tLeft A).columns ((bipro.map (fun _ => g)).pull p) := by
  obtain ⟨W, k, rfl⟩ := p.exists_ker_desc
  have hm : (aid B).Monic := by intro a b h; simpa using h
  rw [Sb.pull_ker_desc, tLeft_columns_ker_desc h,
    tLeft_columns_ker_desc hm, Sb.pull_ker_desc]
  simp only [← tMap_seq, Mor.seq_aid]

end OAI.NumberTheory.Langlands.Shape
