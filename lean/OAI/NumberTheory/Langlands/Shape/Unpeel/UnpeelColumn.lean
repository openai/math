module

public import OAI.NumberTheory.Langlands.Shape.Unpeel
public import OAI.NumberTheory.Langlands.Shape.ShapeColumnReorder
public import OAI.NumberTheory.Langlands.AF.ColumnsBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Unpeeling columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

variable [TensorExact C] {J : Type*} [Finite J]
variable {u : Shape} {e : (s.pair u).pos ≃ t.pos} {A : u.pos → C}
  {X' : t.pos → C}

theorem Unpeel.column (a : Unpeel e A X X') (i : s.pos)
    (p : Sb (copies J (X' (e (.inl i))))) :
    (tRight (u.eval A)).colVia a.frame
      (s.column X i ((bipro.map (fun _ => (a.active i).hom)).pull p)) =
        t.column X' (e (.inl i)) p := by
  rw [AF.colVia_eq_iff]
  exact column_reorder_pull e (fun i => (a.slots i).hom) (.inl i)
    (fun i _ => (a.slots i).hom_monic) p

end OAI.NumberTheory.Langlands.Shape
