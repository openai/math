module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Algebraic
public import OAI.NumberTheory.Langlands.SameJordan
public import OAI.NumberTheory.Langlands.LField.Basic

/-!
# Release after varying the coefficient field
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false


open Module

variable {L L' M M' : Type} [Field L] [Field L'] [CharZero L] [CharZero L']
  [AddCommGroup M] [Module L M] [FiniteDimensional L M]
  [AddCommGroup M'] [Module L' M'] [FiniteDimensional L' M']

/-- For each requested algebraic number, find a number field and
embeddings giving its correct images and supporting extraction release. -/
def Listen (ι : AlgClosure ℚ →+* L) (ι' : AlgClosure ℚ →+* L')
    (A : End L M) (B : End L' M') (r : ℝ) (full : Prop) : Prop :=
  ∀ x, ∃ (E : LField) (j : E →+* L) (j' : E →+* L') (y : E),
    ι x = j y ∧ ι' x = j' y ∧ Release j j' A B r full

variable {A : End L M} {B : End L' M'} {r : ℝ} {full : Prop}
  {ι : AlgClosure ℚ →+* L} {ι' : AlgClosure ℚ →+* L'}

theorem Listen.same (h : Listen ι ι' A B r full) : SameJordan ι ι' A B := by
  obtain ⟨_,_,_,_,_,_,h₀⟩ := h 0
  obtain ⟨ha,hb⟩ := h₀.algebraic
  refine SameJordan.of_nullity ha hb ?_
  intro x n
  obtain ⟨_,_,_,y,hy,hy',rel⟩ := h x
  rw [hy,hy']
  exact rel.null y n

theorem Listen.sharp (h : Listen ι ι' A B r full) (hf : full)
    (x : L) (hx : x ∈ A.charpoly.roots) : Sharp r A x := by
  obtain ⟨u,hu,_⟩ := h.same.roots
  have : x ∈ u.map ι := hu.symm ▸ hx
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp this
  obtain ⟨_,_,_,y,e,_,rel⟩ := h z
  rw [e] at hx ⊢
  exact rel.sharp hf y hx

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
