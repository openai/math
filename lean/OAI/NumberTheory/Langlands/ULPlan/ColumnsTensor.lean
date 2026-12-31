module

public import OAI.NumberTheory.Langlands.ULPlan.ColumnsKernel
public import OAI.NumberTheory.Langlands.ULPlan.Tensor

/-!
# Tensor a column
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable [∀ i, SemTensor (C i)] [P.full.MulClosed] [P.Monoidal] [∀ i, TensorExact (C i)]
  {J : Type*} [Finite J]

theorem columns_tRight (X Y : P.cat) (p : ∀ i, Sb (copies J (X.rep i))) :
    P.columns (X ⊗ₒ Y) (fun i => (tRight (Y.rep i)).columns (p i)) =
      (tRight Y).columns (P.columns X p) := by
  obtain ⟨Z, f, rfl⟩ := P.columns_exists_ker_desc p
  simp only [AF.columns_ker_desc _ (tRight_exact _), P.columns_ker_desc X Z f]
  rw [P.columns_ker_desc _ (Z ⊗ₒ Y)]
  have h (j : J) :
      P.map (X ⊗ₒ Y) (Z ⊗ₒ Y) (fun i => (tRight (Y.rep i)).map (f i j)) =
      (tRight Y).map (P.map X Z (fun i => f i j)) :=
    P.map_whiskerRight X Z Y _
  simp only [h]

theorem columns_tLeft (X Y : P.cat) (p : ∀ i, Sb (copies J (Y.rep i))) :
    P.columns (X ⊗ₒ Y) (fun i => (tLeft (X.rep i)).columns (p i)) =
      (tLeft X).columns (P.columns Y p) := by
  obtain ⟨Z, f, rfl⟩ := P.columns_exists_ker_desc p
  simp only [AF.columns_ker_desc _ (tLeft_exact _), P.columns_ker_desc Y Z f]
  rw [P.columns_ker_desc _ (X ⊗ₒ Z)]
  have h (j : J) :
      P.map (X ⊗ₒ Y) (X ⊗ₒ Z) (fun i => (tLeft (X.rep i)).map (f i j)) =
      (tLeft X).map (P.map Y Z (fun i => f i j)) :=
    P.map_whiskerLeft X Y Z _
  simp only [h]

end OAI.NumberTheory.Langlands.ULPlan
