module

public import OAI.NumberTheory.Langlands.Additive
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# The kit of all nonempty finite labels

Every map is allowed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- All nonempty finite labels. All functions are allowed. -/
def finiteKit : LabelKit where
  Str A := ULift.{1} (PLift (Finite A ∧ Nonempty A))
  rawUnit := ⟨⟨⟨inferInstance, inferInstance⟩⟩⟩
  rawProd := by
    rintro A B ⟨⟨⟨hA, nA⟩⟩⟩ ⟨⟨⟨hB, nB⟩⟩⟩
    exact ⟨⟨⟨inferInstance, inferInstance⟩⟩⟩
  test _ _ _ := True
  nonempty a := a.down.down.2
  test_id _ := True.intro
  test_comp _ _ := True.intro
  test_const _ _ _ := True.intro
  test_fst _ _ := True.intro
  test_snd _ _ := True.intro
  test_pair _ _ := True.intro
  test_symm _ _ := True.intro

instance (A : Lab finiteKit) : Finite A :=
  (ULift.down A.str).down.1

@[simp]
lemma Lab.isMap_finiteKit (A B : Lab finiteKit) (f : A → B) : Lab.IsMap A B f :=
  True.intro

/-- Make a finite label from a nonempty finite type. -/
abbrev Lab.ofFinite (A : Type) [Finite A] [Nonempty A] : Lab finiteKit :=
  ⟨A, ⟨⟨⟨inferInstance, inferInstance⟩⟩⟩⟩

instance (A : ALab finiteKit) : Finite A :=
  (ULift.down A.str).down.1

/-- Make an additive finite label from a finite abelian group. -/
abbrev ALab.ofFinite (A : Type) [Finite A] [AddCommGroup A] : ALab finiteKit where
  carrier := A
  str := (Lab.ofFinite A).str
  plus := True.intro
  minus := True.intro

theorem finiteKit_hasReps : finiteKit.HasReps := by
  refine ⟨ℕ, fun n => Lab.ofFinite (Fin (n + 1)), fun A => ?_⟩
  let := Fintype.ofFinite A
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := A)).ne'
  exact ⟨n, ⟨⟨Fintype.equivFinOfCardEq hn, True.intro⟩⟩⟩

end OAI.NumberTheory.Langlands
