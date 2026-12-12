module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
public import Mathlib.CategoryTheory.Retract

/-!
# A cell containing finitely many given cells

We require just containment as retracts. Easy to arrange by taking cones.
Also arrange for vertex conditions to be preserved.
-/

public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cell

variable {C : Type*} [Category* C]

theorem exists_common_retract_pair (P : C → Prop) (A B : Cell C)
    (hA : ∀ i, P (A.X i)) (hB : ∀ i, P (B.X i)) :
    ∃ D : Cell C, (∀ i, P (D.X i)) ∧ Nonempty (Retract A D) ∧ Nonempty (Retract B D) := by
  let f : A.shift (-1) ⟶ B := 0
  refine ⟨cone f, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · rintro (i|i)
    · exact hA i
    · exact hB i
  · let e : A ≅ (A.shift (-1)).shift 1 :=
      A.shiftZeroIso.symm ≪≫
        eqToIso (congrArg A.shift (neg_add_cancel (1 : ℤ)).symm) ≪≫ A.shiftAddIso _ _
    exact (Retract.ofIso e).trans
      ⟨coneLift f (𝟙 _) (by simp [f]), πCone f, by simp⟩
  · exact ⟨inCone f, coneDesc f (𝟙 _) (by simp [f]), by simp⟩

theorem exists_common_retract (P : C → Prop) {ι : Type*} [Finite ι]
    (A : ι → Cell C) (h : ∀ i j, P ((A i).X j)) :
    ∃ D : Cell C, (∀ j, P (D.X j)) ∧ ∀ i, Nonempty (Retract (A i) D) := by
  classical
  have aux (s : Finset ι) :
      ∃ D : Cell C, (∀ j, P (D.X j)) ∧ ∀ i ∈ s, Nonempty (Retract (A i) D) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨empty C, fun j => Empty.elim j, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨B,hB,r⟩ := ih
      obtain ⟨D,hD,r₁,⟨r₂⟩⟩ := exists_common_retract_pair P (A i) B (h i) hB
      refine ⟨D,hD,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact r₁
      · exact (r j hj).map (·.trans r₂)
  let := Fintype.ofFinite ι
  simpa using aux Finset.univ

end OAI.NumberTheory.Transcendence.Cell
