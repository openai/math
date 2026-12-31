module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthRect.Clause
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Compile a clause presentation to a 2×2 matrix and projected kernel.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthRect

open Pair
open scoped Ac

variable {C : Ac} [Tensor C] [Abel C]
  {X Y : C}

/-- Types for two variables (or equations), indexed by Bool; true for output. -/
abbrev duo (A B X Y : C) := fun i : Bool =>
  (Bool.rec (motive := fun _ => C.Obj) A X i) ⊗ₒ
  (Bool.rec (motive := fun _ => C.Obj) B Y i)

theorem Clause.projected {U : Sb (X ⊗ₒ Y)} (h : Clause U) :
    ∃ (A B E F : C) (c : Mor (bipro (duo A B X Y)) (bipro (duo E F X Y))),
      (∀ j i, Entry (bipro.entry c j i)) ∧
      U = (bipro.proj (duo A B X Y) true).push c.ker := by
  obtain ⟨A, B, E, F, c, p, hc, hp, rfl⟩ := h
  let S := duo A B X Y
  let T := duo E F X Y
  let a : ∀ j i, Mor (S i) (T j)
    | false, false => c
    | false, true => 0
    | true, false => p
    | true, true => -aid _
  refine ⟨A, B, E, F, bipro.matrix a, ?_, ?_⟩
  · intro j i
    rw [bipro.entry_matrix]
    cases j <;> cases i
    · exact hc
    · exact .zero
    · exact hp
    · exact (Entry.one X Y).neg
  · have key (x : El (bipro S)) : x ∈ (bipro.matrix a).ker ↔
        (bipro.proj S false x) ∈ c.ker ∧ p (bipro.proj S false x) = bipro.proj S true x := by
      simp [Mor.mem_ker, bipro.matrix_apply, a, neg_add_eq_sub, sub_eq_zero]
    apply Sb.ext
    intro y
    rw [Mor.mem_push, Mor.mem_push]
    constructor
    · rintro ⟨z, hz, rfl⟩
      let x : ∀ i, El (S i)
        | false => z
        | true => p z
      refine ⟨bipro.tuple x, ?_, bipro.proj_tuple x true⟩
      rw [key, bipro.proj_tuple, bipro.proj_tuple]
      exact ⟨hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (key x).mp hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthRect
